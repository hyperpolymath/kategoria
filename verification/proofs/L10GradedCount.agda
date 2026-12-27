-- SPDX-License-Identifier: CC-BY-SA-4.0
--
-- L10GradedCount: the usage of a variable in L10Graded bounds a plain
-- occurrence count, so "usage 1" means "occurs exactly once" in the
-- following stated sense.
--
-- The count `Occ t y n` follows one path through the conditionals and
-- counts occurrences of y, where an occurrence inside the argument of a
-- function (or the scrutinee of a `split`) of usage
--     0 is not counted        (justified by L10Graded.grade0-irrelevant),
--     1 is counted once,
--     ω is counted twice      (it may be copied; never "once").
--
-- Checked: `occ-sound` (abs n ≼ usage), `used-once`, `used-never`,
-- and `occ-exists` (every term and variable has such a count).
-- This is a syntactic statement.  No operational semantics with a
-- resource-counting heap is given, so "consumed exactly once at run
-- time" is NOT proved.
--
-- Check:  agda verification/proofs/L10GradedCount.agda
{-# OPTIONS --safe --without-K #-}
module L10GradedCount where

open import Agda.Builtin.Nat using (Nat; zero; suc) renaming (_+_ to _+ℕ_)
open import L10Wall using (_≡_; refl; sym; trans; cong; Unit; tt; _×_; _,_; bool; unit; _⊗_)
open import L10Graded
open _×_

------------------------------------------------------------------------
-- Arithmetic of usages.

+-𝟘 : ∀ a → a + 𝟘 ≡ a
+-𝟘 𝟘 = refl
+-𝟘 𝟙 = refl
+-𝟘 ω = refl

+-ω : ∀ a → a + ω ≡ ω
+-ω 𝟘 = refl
+-ω 𝟙 = refl
+-ω ω = refl

≼-trans : ∀ {a b c} → a ≼ b → b ≼ c → a ≼ c
≼-trans ≼-refl q    = q
≼-trans ≼-ω ≼-refl  = ≼-ω
≼-trans ≼-ω ≼-ω     = ≼-ω

≼-resp : ∀ {a a′ b b′} → a ≡ a′ → b ≡ b′ → a′ ≼ b′ → a ≼ b
≼-resp refl refl p = p

+-mono : ∀ a {a′} b {b′} → a ≼ a′ → b ≼ b′ → a + b ≼ a′ + b′
+-mono a b ≼-refl ≼-refl = ≼-refl
+-mono a b ≼-ω    q      = ≼-ω
+-mono a b ≼-refl ≼-ω    = ≼-resp refl (+-ω a) ≼-ω

*-mono : ∀ q {a a′} → a ≼ a′ → q * a ≼ q * a′
*-mono q ≼-refl = ≼-refl
*-mono 𝟘 ≼-ω    = ≼-refl
*-mono 𝟙 ≼-ω    = ≼-ω
*-mono ω ≼-ω    = ≼-ω

⊔-l : ∀ a b → a ≼ a ⊔ b
⊔-l 𝟘 𝟘 = ≼-refl
⊔-l 𝟘 𝟙 = ≼-ω
⊔-l 𝟘 ω = ≼-ω
⊔-l 𝟙 𝟘 = ≼-ω
⊔-l 𝟙 𝟙 = ≼-refl
⊔-l 𝟙 ω = ≼-ω
⊔-l ω b = ≼-refl

⊔-r : ∀ a b → b ≼ a ⊔ b
⊔-r 𝟘 𝟘 = ≼-refl
⊔-r 𝟘 𝟙 = ≼-ω
⊔-r 𝟘 ω = ≼-refl
⊔-r 𝟙 𝟘 = ≼-ω
⊔-r 𝟙 𝟙 = ≼-refl
⊔-r 𝟙 ω = ≼-refl
⊔-r ω b = ≼-ω

-- Counts to usages: 0, 1, many.
abs : Nat → Q
abs 0             = 𝟘
abs 1             = 𝟙
abs (suc (suc n)) = ω

abs-+ : ∀ m n → abs (m +ℕ n) ≡ abs m + abs n
abs-+ 0 n                 = refl
abs-+ 1 0                 = refl
abs-+ 1 1                 = refl
abs-+ 1 (suc (suc n))     = refl
abs-+ (suc (suc m)) n     = refl

abs-double : ∀ m → abs (m +ℕ m) ≡ ω * abs m
abs-double 0             = refl
abs-double 1             = refl
abs-double (suc (suc m)) = refl

------------------------------------------------------------------------
-- Looking a variable up in a usage vector.

lk : ∀ {Γ A} → U Γ → Var Γ A → Q
lk γ z     = snd γ
lk γ (s x) = lk (fst γ) x

lk-zeros : ∀ {Γ A} (y : Var Γ A) → lk (zeros Γ) y ≡ 𝟘
lk-zeros z     = refl
lk-zeros (s y) = lk-zeros y

lk-⊕ : ∀ {Γ A} (γ δ : U Γ) (y : Var Γ A) → lk (γ ⊕ δ) y ≡ lk γ y + lk δ y
lk-⊕ γ δ z     = refl
lk-⊕ γ δ (s y) = lk-⊕ (fst γ) (fst δ) y

lk-⊛ : ∀ {Γ A} q (γ : U Γ) (y : Var Γ A) → lk (q ⊛ γ) y ≡ q * lk γ y
lk-⊛ q γ z     = refl
lk-⊛ q γ (s y) = lk-⊛ q (fst γ) y

lk-⊔ : ∀ {Γ A} (γ δ : U Γ) (y : Var Γ A) → lk (γ ⊔ᵥ δ) y ≡ lk γ y ⊔ lk δ y
lk-⊔ γ δ z     = refl
lk-⊔ γ δ (s y) = lk-⊔ (fst γ) (fst δ) y

-- 1 if the two variables are the same position, else 0.
hit : ∀ {Γ A B} → Var Γ A → Var Γ B → Nat
hit z     z     = 1
hit z     (s y) = 0
hit (s x) z     = 0
hit (s x) (s y) = hit x y

lk-only : ∀ {Γ A B} (x : Var Γ A) (y : Var Γ B) → lk (only x) y ≡ abs (hit x y)
lk-only z     z     = refl
lk-only z     (s y) = lk-zeros y
lk-only (s x) z     = refl
lk-only (s x) (s y) = lk-only x y

------------------------------------------------------------------------
-- Occurrence counts along one path through the conditionals.

data Occ : ∀ {Γ A B} → Tm Γ A → Var Γ B → Nat → Set where
  o-var    : ∀ {Γ A B} {x : Var Γ A} {y : Var Γ B} → Occ (var x) y (hit x y)
  o-lam    : ∀ {Γ A B C q} {t : Tm (Γ ▸ A) B} {y : Var Γ C} {n}
           → Occ t (s y) n → Occ (lam {q = q} t) y n
  o-app𝟘   : ∀ {Γ A B C} {f : Tm Γ (A ⇒[ 𝟘 ] B)} {a : Tm Γ A} {y : Var Γ C} {n}
           → Occ f y n → Occ (app f a) y n
  o-app𝟙   : ∀ {Γ A B C} {f : Tm Γ (A ⇒[ 𝟙 ] B)} {a : Tm Γ A} {y : Var Γ C} {n m}
           → Occ f y n → Occ a y m → Occ (app f a) y (n +ℕ m)
  o-appω   : ∀ {Γ A B C} {f : Tm Γ (A ⇒[ ω ] B)} {a : Tm Γ A} {y : Var Γ C} {n m}
           → Occ f y n → Occ a y m → Occ (app f a) y (n +ℕ (m +ℕ m))
  o-tt     : ∀ {Γ C} {y : Var Γ C} → Occ tt y 0
  o-true   : ∀ {Γ C} {y : Var Γ C} → Occ true y 0
  o-false  : ∀ {Γ C} {y : Var Γ C} → Occ false y 0
  o-then   : ∀ {Γ A C} {b : Tm Γ (Dat bool)} {t e : Tm Γ A} {y : Var Γ C} {n m}
           → Occ b y n → Occ t y m → Occ (if b t e) y (n +ℕ m)
  o-else   : ∀ {Γ A C} {b : Tm Γ (Dat bool)} {t e : Tm Γ A} {y : Var Γ C} {n m}
           → Occ b y n → Occ e y m → Occ (if b t e) y (n +ℕ m)
  o-pair   : ∀ {Γ c d C} {a : Tm Γ (Dat c)} {b : Tm Γ (Dat d)} {y : Var Γ C} {n m}
           → Occ a y n → Occ b y m → Occ (pair a b) y (n +ℕ m)
  o-split𝟘 : ∀ {Γ c d A C} {p : Tm Γ (Dat (c ⊗ d))} {t : Tm ((Γ ▸ Dat c) ▸ Dat d) A}
             {y : Var Γ C} {m}
           → Occ t (s (s y)) m → Occ (split 𝟘 p t) y m
  o-split𝟙 : ∀ {Γ c d A C} {p : Tm Γ (Dat (c ⊗ d))} {t : Tm ((Γ ▸ Dat c) ▸ Dat d) A}
             {y : Var Γ C} {n m}
           → Occ p y n → Occ t (s (s y)) m → Occ (split 𝟙 p t) y (n +ℕ m)
  o-splitω : ∀ {Γ c d A C} {p : Tm Γ (Dat (c ⊗ d))} {t : Tm ((Γ ▸ Dat c) ▸ Dat d) A}
             {y : Var Γ C} {n m}
           → Occ p y n → Occ t (s (s y)) m → Occ (split ω p t) y ((n +ℕ n) +ℕ m)
  o-ua     : ∀ {Γ c d C} {i : IsoS c d} {y : Var Γ C} → Occ (ua i) y 0
  o-transp : ∀ {Γ c d C} {p : Tm Γ (Id c d)} {t : Tm Γ (Dat c)} {y : Var Γ C} {n m}
           → Occ p y n → Occ t y m → Occ (transp p t) y (n +ℕ m)

≡→≼ : ∀ {a b} → a ≡ b → a ≼ b
≡→≼ refl = ≼-refl

-- The usage bounds the count.
occ-sound : ∀ {Γ A B} {t : Tm Γ A} {y : Var Γ B} {n} → Occ t y n → abs n ≼ lk (use t) y
occ-sound (o-var {x = x} {y}) = ≡→≼ (sym (lk-only x y))
occ-sound (o-lam o) = occ-sound o
occ-sound (o-app𝟘 {f = f} {a} {y} o) =
  ≼-resp refl (trans (lk-⊕ (use f) (𝟘 ⊛ use a) y)
              (trans (cong (lk (use f) y +_) (lk-⊛ 𝟘 (use a) y)) (+-𝟘 _)))
         (occ-sound o)
occ-sound (o-app𝟙 {f = f} {a} {y} {n} {m} o o′) =
  ≼-resp (abs-+ n m)
         (trans (lk-⊕ (use f) (𝟙 ⊛ use a) y) (cong (lk (use f) y +_) (lk-⊛ 𝟙 (use a) y)))
         (+-mono (abs n) (abs m) (occ-sound o) (occ-sound o′))
occ-sound (o-appω {f = f} {a} {y} {n} {m} o o′) =
  ≼-resp (trans (abs-+ n (m +ℕ m)) (cong (abs n +_) (abs-double m)))
         (trans (lk-⊕ (use f) (ω ⊛ use a) y) (cong (lk (use f) y +_) (lk-⊛ ω (use a) y)))
         (+-mono (abs n) (ω * abs m) (occ-sound o) (*-mono ω (occ-sound o′)))
occ-sound (o-tt {y = y})    = ≡→≼ (sym (lk-zeros y))
occ-sound (o-true {y = y})  = ≡→≼ (sym (lk-zeros y))
occ-sound (o-false {y = y}) = ≡→≼ (sym (lk-zeros y))
occ-sound (o-then {b = b} {t} {e} {y} {n} {m} o o′) =
  ≼-resp (abs-+ n m)
         (trans (lk-⊕ (use b) (use t ⊔ᵥ use e) y) (cong (lk (use b) y +_) (lk-⊔ (use t) (use e) y)))
         (+-mono (abs n) (abs m) (occ-sound o)
                 (≼-trans (occ-sound o′) (⊔-l (lk (use t) y) (lk (use e) y))))
occ-sound (o-else {b = b} {t} {e} {y} {n} {m} o o′) =
  ≼-resp (abs-+ n m)
         (trans (lk-⊕ (use b) (use t ⊔ᵥ use e) y) (cong (lk (use b) y +_) (lk-⊔ (use t) (use e) y)))
         (+-mono (abs n) (abs m) (occ-sound o)
                 (≼-trans (occ-sound o′) (⊔-r (lk (use t) y) (lk (use e) y))))
occ-sound (o-pair {a = a} {b} {y} {n} {m} o o′) =
  ≼-resp (abs-+ n m) (lk-⊕ (use a) (use b) y)
         (+-mono (abs n) (abs m) (occ-sound o) (occ-sound o′))
occ-sound (o-split𝟘 {p = p} {t} {y} o) =
  ≼-resp refl (trans (lk-⊕ (𝟘 ⊛ use p) (fst (fst (use t))) y)
                     (cong (_+ lk (fst (fst (use t))) y) (lk-⊛ 𝟘 (use p) y)))
         (occ-sound o)
occ-sound (o-split𝟙 {p = p} {t} {y} {n} {m} o o′) =
  ≼-resp (abs-+ n m)
         (trans (lk-⊕ (𝟙 ⊛ use p) (fst (fst (use t))) y)
                (cong (_+ lk (fst (fst (use t))) y) (lk-⊛ 𝟙 (use p) y)))
         (+-mono (abs n) (abs m) (occ-sound o) (occ-sound o′))
occ-sound (o-splitω {p = p} {t} {y} {n} {m} o o′) =
  ≼-resp (trans (abs-+ (n +ℕ n) m) (cong (_+ abs m) (abs-double n)))
         (trans (lk-⊕ (ω ⊛ use p) (fst (fst (use t))) y)
                (cong (_+ lk (fst (fst (use t))) y) (lk-⊛ ω (use p) y)))
         (+-mono (ω * abs n) (abs m) (*-mono ω (occ-sound o)) (occ-sound o′))
occ-sound (o-ua {y = y}) = ≡→≼ (sym (lk-zeros y))
occ-sound (o-transp {p = p} {t} {y} {n} {m} o o′) =
  ≼-resp (abs-+ n m) (lk-⊕ (use p) (use t) y)
         (+-mono (abs n) (abs m) (occ-sound o) (occ-sound o′))

------------------------------------------------------------------------
-- Usage 1 means exactly one occurrence; usage 0 means none.

private
  ≼𝟙 : ∀ {a} → a ≼ 𝟙 → a ≡ 𝟙
  ≼𝟙 ≼-refl = refl

  ≼𝟘 : ∀ {a} → a ≼ 𝟘 → a ≡ 𝟘
  ≼𝟘 ≼-refl = refl

  abs-𝟙 : ∀ n → abs n ≡ 𝟙 → n ≡ 1
  abs-𝟙 0 ()
  abs-𝟙 1 e = refl
  abs-𝟙 (suc (suc n)) ()

  abs-𝟘 : ∀ n → abs n ≡ 𝟘 → n ≡ 0
  abs-𝟘 0 e = refl
  abs-𝟘 1 ()
  abs-𝟘 (suc (suc n)) ()

  ≼-to : ∀ {a b c} → a ≼ b → b ≡ c → a ≼ c
  ≼-to p refl = p

used-once : ∀ {Γ A B} {t : Tm Γ A} {y : Var Γ B} {n}
          → lk (use t) y ≡ 𝟙 → Occ t y n → n ≡ 1
used-once {n = n} e o = abs-𝟙 n (≼𝟙 (≼-to (occ-sound o) e))

used-never : ∀ {Γ A B} {t : Tm Γ A} {y : Var Γ B} {n}
           → lk (use t) y ≡ 𝟘 → Occ t y n → n ≡ 0
used-never {n = n} e o = abs-𝟘 n (≼𝟘 (≼-to (occ-sound o) e))

-- The statements above are not vacuous: a count always exists.
record Count {Γ A B} (t : Tm Γ A) (y : Var Γ B) : Set where
  constructor count
  field
    num : Nat
    occ : Occ t y num

occ-exists : ∀ {Γ A B} (t : Tm Γ A) (y : Var Γ B) → Count t y
occ-exists (var x) y = count _ o-var
occ-exists (lam t) y with occ-exists t (s y)
... | count n o = count n (o-lam o)
occ-exists (app {q = 𝟘} f a) y with occ-exists f y
... | count n o = count n (o-app𝟘 o)
occ-exists (app {q = 𝟙} f a) y with occ-exists f y | occ-exists a y
... | count n o | count m o′ = count _ (o-app𝟙 o o′)
occ-exists (app {q = ω} f a) y with occ-exists f y | occ-exists a y
... | count n o | count m o′ = count _ (o-appω o o′)
occ-exists tt y = count 0 o-tt
occ-exists true y = count 0 o-true
occ-exists false y = count 0 o-false
occ-exists (if b t e) y with occ-exists b y | occ-exists t y
... | count n o | count m o′ = count _ (o-then o o′)
occ-exists (pair a b) y with occ-exists a y | occ-exists b y
... | count n o | count m o′ = count _ (o-pair o o′)
occ-exists (split 𝟘 p t) y with occ-exists t (s (s y))
... | count m o′ = count _ (o-split𝟘 o′)
occ-exists (split 𝟙 p t) y with occ-exists p y | occ-exists t (s (s y))
... | count n o | count m o′ = count _ (o-split𝟙 o o′)
occ-exists (split ω p t) y with occ-exists p y | occ-exists t (s (s y))
... | count n o | count m o′ = count _ (o-splitω o o′)
occ-exists (ua i) y = count 0 o-ua
occ-exists (transp p t) y with occ-exists p y | occ-exists t y
... | count n o | count m o′ = count _ (o-transp o o′)

-- Example: in  λ p. λ x. transp p x  each of p and x occurs exactly once.
example-once : ∀ {n} → Occ transp-term (s z) n → n ≡ 1
example-once = used-once refl
