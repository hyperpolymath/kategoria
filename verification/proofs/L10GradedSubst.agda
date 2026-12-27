-- SPDX-License-Identifier: CC-BY-SA-4.0
--
-- L10GradedSubst: renaming and substitution for L10Graded, with the
-- usage arithmetic.
--
-- Checked:
--   * `rename-use`, `subst-use` : the usage of a renamed / substituted
--     term is bounded by the usage of the term multiplied by the matrix
--     of usages of what is substituted (`mul`);
--   * `rename-WG`, `subst-WG`   : well-gradedness is preserved;
--   * `subst1-use`              : for one variable,
--         use (t [ u ]) ≼ᵥ fst (use t) ⊕ snd (use t) ⊛ use u.
-- The bound is ≼ᵥ, not equality, because the two branches of a
-- conditional are joined with ⊔ and a renaming may identify variables.
-- NOT checked: that substitution commutes with the interpretation.
--
-- Check:  agda verification/proofs/L10GradedSubst.agda
{-# OPTIONS --safe --without-K #-}
module L10GradedSubst where

open import L10Wall using (_≡_; refl; sym; trans; cong; Unit; tt; _×_; _,_; bool; unit; _⊗_)
open import L10Model using (cong,)
open import L10Graded
open import L10GradedCount
  using (+-𝟘; +-ω; ≼-trans; ≼-resp; +-mono; *-mono; ⊔-l; ⊔-r; ≡→≼)
open _×_

cong₂ : ∀ {A B C : Set} (f : A → B → C) {a a′ b b′} → a ≡ a′ → b ≡ b′ → f a b ≡ f a′ b′
cong₂ f refl refl = refl

------------------------------------------------------------------------
-- Semiring laws for usages (by cases).

+-inter : ∀ a b c d → (a + b) + (c + d) ≡ (a + c) + (b + d)
+-inter 𝟘 𝟘 𝟘 𝟘 = refl
+-inter 𝟘 𝟘 𝟘 𝟙 = refl
+-inter 𝟘 𝟘 𝟘 ω = refl
+-inter 𝟘 𝟘 𝟙 𝟘 = refl
+-inter 𝟘 𝟘 𝟙 𝟙 = refl
+-inter 𝟘 𝟘 𝟙 ω = refl
+-inter 𝟘 𝟘 ω 𝟘 = refl
+-inter 𝟘 𝟘 ω 𝟙 = refl
+-inter 𝟘 𝟘 ω ω = refl
+-inter 𝟘 𝟙 𝟘 𝟘 = refl
+-inter 𝟘 𝟙 𝟘 𝟙 = refl
+-inter 𝟘 𝟙 𝟘 ω = refl
+-inter 𝟘 𝟙 𝟙 𝟘 = refl
+-inter 𝟘 𝟙 𝟙 𝟙 = refl
+-inter 𝟘 𝟙 𝟙 ω = refl
+-inter 𝟘 𝟙 ω 𝟘 = refl
+-inter 𝟘 𝟙 ω 𝟙 = refl
+-inter 𝟘 𝟙 ω ω = refl
+-inter 𝟘 ω 𝟘 𝟘 = refl
+-inter 𝟘 ω 𝟘 𝟙 = refl
+-inter 𝟘 ω 𝟘 ω = refl
+-inter 𝟘 ω 𝟙 𝟘 = refl
+-inter 𝟘 ω 𝟙 𝟙 = refl
+-inter 𝟘 ω 𝟙 ω = refl
+-inter 𝟘 ω ω 𝟘 = refl
+-inter 𝟘 ω ω 𝟙 = refl
+-inter 𝟘 ω ω ω = refl
+-inter 𝟙 𝟘 𝟘 𝟘 = refl
+-inter 𝟙 𝟘 𝟘 𝟙 = refl
+-inter 𝟙 𝟘 𝟘 ω = refl
+-inter 𝟙 𝟘 𝟙 𝟘 = refl
+-inter 𝟙 𝟘 𝟙 𝟙 = refl
+-inter 𝟙 𝟘 𝟙 ω = refl
+-inter 𝟙 𝟘 ω 𝟘 = refl
+-inter 𝟙 𝟘 ω 𝟙 = refl
+-inter 𝟙 𝟘 ω ω = refl
+-inter 𝟙 𝟙 𝟘 𝟘 = refl
+-inter 𝟙 𝟙 𝟘 𝟙 = refl
+-inter 𝟙 𝟙 𝟘 ω = refl
+-inter 𝟙 𝟙 𝟙 𝟘 = refl
+-inter 𝟙 𝟙 𝟙 𝟙 = refl
+-inter 𝟙 𝟙 𝟙 ω = refl
+-inter 𝟙 𝟙 ω 𝟘 = refl
+-inter 𝟙 𝟙 ω 𝟙 = refl
+-inter 𝟙 𝟙 ω ω = refl
+-inter 𝟙 ω 𝟘 𝟘 = refl
+-inter 𝟙 ω 𝟘 𝟙 = refl
+-inter 𝟙 ω 𝟘 ω = refl
+-inter 𝟙 ω 𝟙 𝟘 = refl
+-inter 𝟙 ω 𝟙 𝟙 = refl
+-inter 𝟙 ω 𝟙 ω = refl
+-inter 𝟙 ω ω 𝟘 = refl
+-inter 𝟙 ω ω 𝟙 = refl
+-inter 𝟙 ω ω ω = refl
+-inter ω 𝟘 𝟘 𝟘 = refl
+-inter ω 𝟘 𝟘 𝟙 = refl
+-inter ω 𝟘 𝟘 ω = refl
+-inter ω 𝟘 𝟙 𝟘 = refl
+-inter ω 𝟘 𝟙 𝟙 = refl
+-inter ω 𝟘 𝟙 ω = refl
+-inter ω 𝟘 ω 𝟘 = refl
+-inter ω 𝟘 ω 𝟙 = refl
+-inter ω 𝟘 ω ω = refl
+-inter ω 𝟙 𝟘 𝟘 = refl
+-inter ω 𝟙 𝟘 𝟙 = refl
+-inter ω 𝟙 𝟘 ω = refl
+-inter ω 𝟙 𝟙 𝟘 = refl
+-inter ω 𝟙 𝟙 𝟙 = refl
+-inter ω 𝟙 𝟙 ω = refl
+-inter ω 𝟙 ω 𝟘 = refl
+-inter ω 𝟙 ω 𝟙 = refl
+-inter ω 𝟙 ω ω = refl
+-inter ω ω 𝟘 𝟘 = refl
+-inter ω ω 𝟘 𝟙 = refl
+-inter ω ω 𝟘 ω = refl
+-inter ω ω 𝟙 𝟘 = refl
+-inter ω ω 𝟙 𝟙 = refl
+-inter ω ω 𝟙 ω = refl
+-inter ω ω ω 𝟘 = refl
+-inter ω ω ω 𝟙 = refl
+-inter ω ω ω ω = refl

*-distribʳ : ∀ q r a → (q + r) * a ≡ q * a + r * a
*-distribʳ 𝟘 𝟘 𝟘 = refl
*-distribʳ 𝟘 𝟘 𝟙 = refl
*-distribʳ 𝟘 𝟘 ω = refl
*-distribʳ 𝟘 𝟙 𝟘 = refl
*-distribʳ 𝟘 𝟙 𝟙 = refl
*-distribʳ 𝟘 𝟙 ω = refl
*-distribʳ 𝟘 ω 𝟘 = refl
*-distribʳ 𝟘 ω 𝟙 = refl
*-distribʳ 𝟘 ω ω = refl
*-distribʳ 𝟙 𝟘 𝟘 = refl
*-distribʳ 𝟙 𝟘 𝟙 = refl
*-distribʳ 𝟙 𝟘 ω = refl
*-distribʳ 𝟙 𝟙 𝟘 = refl
*-distribʳ 𝟙 𝟙 𝟙 = refl
*-distribʳ 𝟙 𝟙 ω = refl
*-distribʳ 𝟙 ω 𝟘 = refl
*-distribʳ 𝟙 ω 𝟙 = refl
*-distribʳ 𝟙 ω ω = refl
*-distribʳ ω 𝟘 𝟘 = refl
*-distribʳ ω 𝟘 𝟙 = refl
*-distribʳ ω 𝟘 ω = refl
*-distribʳ ω 𝟙 𝟘 = refl
*-distribʳ ω 𝟙 𝟙 = refl
*-distribʳ ω 𝟙 ω = refl
*-distribʳ ω ω 𝟘 = refl
*-distribʳ ω ω 𝟙 = refl
*-distribʳ ω ω ω = refl

*-distribˡ : ∀ q a b → q * (a + b) ≡ q * a + q * b
*-distribˡ 𝟘 𝟘 𝟘 = refl
*-distribˡ 𝟘 𝟘 𝟙 = refl
*-distribˡ 𝟘 𝟘 ω = refl
*-distribˡ 𝟘 𝟙 𝟘 = refl
*-distribˡ 𝟘 𝟙 𝟙 = refl
*-distribˡ 𝟘 𝟙 ω = refl
*-distribˡ 𝟘 ω 𝟘 = refl
*-distribˡ 𝟘 ω 𝟙 = refl
*-distribˡ 𝟘 ω ω = refl
*-distribˡ 𝟙 𝟘 𝟘 = refl
*-distribˡ 𝟙 𝟘 𝟙 = refl
*-distribˡ 𝟙 𝟘 ω = refl
*-distribˡ 𝟙 𝟙 𝟘 = refl
*-distribˡ 𝟙 𝟙 𝟙 = refl
*-distribˡ 𝟙 𝟙 ω = refl
*-distribˡ 𝟙 ω 𝟘 = refl
*-distribˡ 𝟙 ω 𝟙 = refl
*-distribˡ 𝟙 ω ω = refl
*-distribˡ ω 𝟘 𝟘 = refl
*-distribˡ ω 𝟘 𝟙 = refl
*-distribˡ ω 𝟘 ω = refl
*-distribˡ ω 𝟙 𝟘 = refl
*-distribˡ ω 𝟙 𝟙 = refl
*-distribˡ ω 𝟙 ω = refl
*-distribˡ ω ω 𝟘 = refl
*-distribˡ ω ω 𝟙 = refl
*-distribˡ ω ω ω = refl

*-assoc : ∀ q r a → (q * r) * a ≡ q * (r * a)
*-assoc 𝟘 𝟘 𝟘 = refl
*-assoc 𝟘 𝟘 𝟙 = refl
*-assoc 𝟘 𝟘 ω = refl
*-assoc 𝟘 𝟙 𝟘 = refl
*-assoc 𝟘 𝟙 𝟙 = refl
*-assoc 𝟘 𝟙 ω = refl
*-assoc 𝟘 ω 𝟘 = refl
*-assoc 𝟘 ω 𝟙 = refl
*-assoc 𝟘 ω ω = refl
*-assoc 𝟙 𝟘 𝟘 = refl
*-assoc 𝟙 𝟘 𝟙 = refl
*-assoc 𝟙 𝟘 ω = refl
*-assoc 𝟙 𝟙 𝟘 = refl
*-assoc 𝟙 𝟙 𝟙 = refl
*-assoc 𝟙 𝟙 ω = refl
*-assoc 𝟙 ω 𝟘 = refl
*-assoc 𝟙 ω 𝟙 = refl
*-assoc 𝟙 ω ω = refl
*-assoc ω 𝟘 𝟘 = refl
*-assoc ω 𝟘 𝟙 = refl
*-assoc ω 𝟘 ω = refl
*-assoc ω 𝟙 𝟘 = refl
*-assoc ω 𝟙 𝟙 = refl
*-assoc ω 𝟙 ω = refl
*-assoc ω ω 𝟘 = refl
*-assoc ω ω 𝟙 = refl
*-assoc ω ω ω = refl

*-𝟘 : ∀ q → q * 𝟘 ≡ 𝟘
*-𝟘 𝟘 = refl
*-𝟘 𝟙 = refl
*-𝟘 ω = refl

*-𝟙 : ∀ q → q * 𝟙 ≡ q
*-𝟙 𝟘 = refl
*-𝟙 𝟙 = refl
*-𝟙 ω = refl

*-monoˡ : ∀ {q q′} a → q ≼ q′ → q * a ≼ q′ * a
*-monoˡ a ≼-refl = ≼-refl
*-monoˡ {𝟘} 𝟘 ≼-ω = ≼-refl
*-monoˡ {𝟘} 𝟙 ≼-ω = ≼-ω
*-monoˡ {𝟘} ω ≼-ω = ≼-ω
*-monoˡ {𝟙} 𝟘 ≼-ω = ≼-refl
*-monoˡ {𝟙} 𝟙 ≼-ω = ≼-ω
*-monoˡ {𝟙} ω ≼-ω = ≼-refl
*-monoˡ {ω} a ≼-ω = ≼-refl

⊔-lub : ∀ {a b c} → a ≼ c → b ≼ c → a ⊔ b ≼ c
⊔-lub {a} {b} ≼-ω q = ≼-ω
⊔-lub {a} {b} ≼-refl ≼-ω = ≼-ω
⊔-lub {𝟘} ≼-refl ≼-refl = ≼-refl
⊔-lub {𝟙} ≼-refl ≼-refl = ≼-refl
⊔-lub {ω} ≼-refl ≼-refl = ≼-refl

------------------------------------------------------------------------
-- Usage vectors: order and laws.

infix 4 _≼ᵥ_

_≼ᵥ_ : ∀ {Γ} → U Γ → U Γ → Set
_≼ᵥ_ {∅}     γ δ = Unit
_≼ᵥ_ {Γ ▸ A} γ δ = (fst γ ≼ᵥ fst δ) × (snd γ ≼ snd δ)

≼ᵥ-refl : ∀ Γ {γ : U Γ} → γ ≼ᵥ γ
≼ᵥ-refl ∅       = tt
≼ᵥ-refl (Γ ▸ A) = ≼ᵥ-refl Γ , ≼-refl

≼ᵥ-trans : ∀ Γ {a b c : U Γ} → a ≼ᵥ b → b ≼ᵥ c → a ≼ᵥ c
≼ᵥ-trans ∅       p q = tt
≼ᵥ-trans (Γ ▸ A) p q = ≼ᵥ-trans Γ (fst p) (fst q) , ≼-trans (snd p) (snd q)

≡→≼ᵥ : ∀ Γ {a b : U Γ} → a ≡ b → a ≼ᵥ b
≡→≼ᵥ Γ refl = ≼ᵥ-refl Γ

⊕-mono : ∀ Γ {a a′ b b′ : U Γ} → a ≼ᵥ a′ → b ≼ᵥ b′ → a ⊕ b ≼ᵥ a′ ⊕ b′
⊕-mono ∅       p q = tt
⊕-mono (Γ ▸ A) {a} {a′} {b} {b′} p q =
  ⊕-mono Γ (fst p) (fst q) , +-mono (snd a) (snd b) (snd p) (snd q)

⊛-monoʳ : ∀ Γ q {a a′ : U Γ} → a ≼ᵥ a′ → q ⊛ a ≼ᵥ q ⊛ a′
⊛-monoʳ ∅       q p = tt
⊛-monoʳ (Γ ▸ A) q p = ⊛-monoʳ Γ q (fst p) , *-mono q (snd p)

⊛-monoˡ : ∀ Γ {q q′} (a : U Γ) → q ≼ q′ → q ⊛ a ≼ᵥ q′ ⊛ a
⊛-monoˡ ∅       a p = tt
⊛-monoˡ (Γ ▸ A) a p = ⊛-monoˡ Γ (fst a) p , *-monoˡ (snd a) p

⊔ᵥ-l : ∀ Γ (a b : U Γ) → a ≼ᵥ a ⊔ᵥ b
⊔ᵥ-l ∅       a b = tt
⊔ᵥ-l (Γ ▸ A) a b = ⊔ᵥ-l Γ (fst a) (fst b) , ⊔-l (snd a) (snd b)

⊔ᵥ-r : ∀ Γ (a b : U Γ) → b ≼ᵥ a ⊔ᵥ b
⊔ᵥ-r ∅       a b = tt
⊔ᵥ-r (Γ ▸ A) a b = ⊔ᵥ-r Γ (fst a) (fst b) , ⊔-r (snd a) (snd b)

⊔ᵥ-lub : ∀ Γ {a b c : U Γ} → a ≼ᵥ c → b ≼ᵥ c → a ⊔ᵥ b ≼ᵥ c
⊔ᵥ-lub ∅       p q = tt
⊔ᵥ-lub (Γ ▸ A) p q = ⊔ᵥ-lub Γ (fst p) (fst q) , ⊔-lub (snd p) (snd q)

⊔ᵥ-mono : ∀ Γ {a a′ b b′ : U Γ} → a ≼ᵥ a′ → b ≼ᵥ b′ → a ⊔ᵥ b ≼ᵥ a′ ⊔ᵥ b′
⊔ᵥ-mono Γ {a′ = a′} {b′ = b′} p q =
  ⊔ᵥ-lub Γ (≼ᵥ-trans Γ p (⊔ᵥ-l Γ a′ b′)) (≼ᵥ-trans Γ q (⊔ᵥ-r Γ a′ b′))

⊕-zerosʳ : ∀ Γ (a : U Γ) → a ⊕ zeros Γ ≡ a
⊕-zerosʳ ∅       tt = refl
⊕-zerosʳ (Γ ▸ A) a  = cong, (⊕-zerosʳ Γ (fst a)) (+-𝟘 (snd a))

⊕-zerosˡ : ∀ Γ (a : U Γ) → zeros Γ ⊕ a ≡ a
⊕-zerosˡ ∅       tt = refl
⊕-zerosˡ (Γ ▸ A) a  = cong, (⊕-zerosˡ Γ (fst a)) refl

⊛-zeros : ∀ Γ q → q ⊛ zeros Γ ≡ zeros Γ
⊛-zeros ∅       q = refl
⊛-zeros (Γ ▸ A) q = cong, (⊛-zeros Γ q) (*-𝟘 q)

𝟘⊛ : ∀ Γ (a : U Γ) → 𝟘 ⊛ a ≡ zeros Γ
𝟘⊛ ∅       a = refl
𝟘⊛ (Γ ▸ A) a = cong, (𝟘⊛ Γ (fst a)) refl

𝟙⊛ : ∀ Γ (a : U Γ) → 𝟙 ⊛ a ≡ a
𝟙⊛ ∅       tt = refl
𝟙⊛ (Γ ▸ A) a  = cong, (𝟙⊛ Γ (fst a)) refl

⊕-inter : ∀ Γ (a b c d : U Γ) → (a ⊕ b) ⊕ (c ⊕ d) ≡ (a ⊕ c) ⊕ (b ⊕ d)
⊕-inter ∅       a b c d = refl
⊕-inter (Γ ▸ A) a b c d =
  cong, (⊕-inter Γ (fst a) (fst b) (fst c) (fst d)) (+-inter (snd a) (snd b) (snd c) (snd d))

⊛-⊕ : ∀ Γ q (a b : U Γ) → q ⊛ (a ⊕ b) ≡ q ⊛ a ⊕ q ⊛ b
⊛-⊕ ∅       q a b = refl
⊛-⊕ (Γ ▸ A) q a b = cong, (⊛-⊕ Γ q (fst a) (fst b)) (*-distribˡ q (snd a) (snd b))

+-⊛ : ∀ Γ q r (a : U Γ) → (q + r) ⊛ a ≡ q ⊛ a ⊕ r ⊛ a
+-⊛ ∅       q r a = refl
+-⊛ (Γ ▸ A) q r a = cong, (+-⊛ Γ q r (fst a)) (*-distribʳ q r (snd a))

*-⊛ : ∀ Γ q r (a : U Γ) → (q * r) ⊛ a ≡ q ⊛ (r ⊛ a)
*-⊛ ∅       q r a = refl
*-⊛ (Γ ▸ A) q r a = cong, (*-⊛ Γ q r (fst a)) (*-assoc q r (snd a))

------------------------------------------------------------------------
-- Multiplying a usage vector by a matrix of rows (one row per variable).

Rows : Ctx → Ctx → Set
Rows Γ Δ = ∀ {A} → Var Γ A → U Δ

mul : ∀ Γ Δ → U Γ → Rows Γ Δ → U Δ
mul ∅       Δ γ M = zeros Δ
mul (Γ ▸ B) Δ γ M = mul Γ Δ (fst γ) (λ x → M (s x)) ⊕ snd γ ⊛ M z

mul-zeros : ∀ Γ Δ (M : Rows Γ Δ) → mul Γ Δ (zeros Γ) M ≡ zeros Δ
mul-zeros ∅       Δ M = refl
mul-zeros (Γ ▸ B) Δ M =
  trans (cong₂ _⊕_ (mul-zeros Γ Δ (λ x → M (s x))) (𝟘⊛ Δ (M z))) (⊕-zerosʳ Δ (zeros Δ))

mul-⊕ : ∀ Γ Δ (γ δ : U Γ) (M : Rows Γ Δ)
      → mul Γ Δ (γ ⊕ δ) M ≡ mul Γ Δ γ M ⊕ mul Γ Δ δ M
mul-⊕ ∅       Δ γ δ M = sym (⊕-zerosʳ Δ (zeros Δ))
mul-⊕ (Γ ▸ B) Δ γ δ M =
  trans (cong₂ _⊕_ (mul-⊕ Γ Δ (fst γ) (fst δ) (λ x → M (s x))) (+-⊛ Δ (snd γ) (snd δ) (M z)))
        (⊕-inter Δ (mul Γ Δ (fst γ) (λ x → M (s x))) (mul Γ Δ (fst δ) (λ x → M (s x)))
                   (snd γ ⊛ M z) (snd δ ⊛ M z))

mul-⊛ : ∀ Γ Δ q (γ : U Γ) (M : Rows Γ Δ) → mul Γ Δ (q ⊛ γ) M ≡ q ⊛ mul Γ Δ γ M
mul-⊛ ∅       Δ q γ M = sym (⊛-zeros Δ q)
mul-⊛ (Γ ▸ B) Δ q γ M =
  trans (cong₂ _⊕_ (mul-⊛ Γ Δ q (fst γ) (λ x → M (s x))) (*-⊛ Δ q (snd γ) (M z)))
        (sym (⊛-⊕ Δ q (mul Γ Δ (fst γ) (λ x → M (s x))) (snd γ ⊛ M z)))

mul-monoˡ : ∀ Γ Δ {γ γ′ : U Γ} (M : Rows Γ Δ) → γ ≼ᵥ γ′ → mul Γ Δ γ M ≼ᵥ mul Γ Δ γ′ M
mul-monoˡ ∅       Δ M p = ≼ᵥ-refl Δ
mul-monoˡ (Γ ▸ B) Δ M p =
  ⊕-mono Δ (mul-monoˡ Γ Δ (λ x → M (s x)) (fst p)) (⊛-monoˡ Δ (M z) (snd p))

mul-monoʳ : ∀ Γ Δ (γ : U Γ) {M N : Rows Γ Δ}
          → (∀ {A} (x : Var Γ A) → M x ≼ᵥ N x) → mul Γ Δ γ M ≼ᵥ mul Γ Δ γ N
mul-monoʳ ∅       Δ γ h = ≼ᵥ-refl Δ
mul-monoʳ (Γ ▸ B) Δ γ h =
  ⊕-mono Δ (mul-monoʳ Γ Δ (fst γ) (λ x → h (s x))) (⊛-monoʳ Δ (snd γ) (h z))

mul-⊔ : ∀ Γ Δ (γ δ : U Γ) (M : Rows Γ Δ)
      → mul Γ Δ γ M ⊔ᵥ mul Γ Δ δ M ≼ᵥ mul Γ Δ (γ ⊔ᵥ δ) M
mul-⊔ Γ Δ γ δ M =
  ⊔ᵥ-lub Δ (mul-monoˡ Γ Δ M (⊔ᵥ-l Γ γ δ)) (mul-monoˡ Γ Δ M (⊔ᵥ-r Γ γ δ))

mul-only : ∀ {Γ A} Δ (x : Var Γ A) (M : Rows Γ Δ) → mul Γ Δ (only x) M ≡ M x
mul-only {Γ ▸ A} Δ z M =
  trans (cong₂ _⊕_ (mul-zeros Γ Δ (λ x → M (s x))) (𝟙⊛ Δ (M z))) (⊕-zerosˡ Δ (M z))
mul-only {Γ ▸ B} Δ (s x) M =
  trans (cong₂ _⊕_ (mul-only Δ x (λ y → M (s y))) (𝟘⊛ Δ (M z))) (⊕-zerosʳ Δ (M (s x)))

-- Rows padded with a 0 in a new last column.
pad : ∀ {Γ Δ} (B : Ty) → Rows Γ Δ → Rows Γ (Δ ▸ B)
pad B M x = M x , 𝟘

mul-pad : ∀ Γ Δ (B : Ty) (γ : U Γ) (M : Rows Γ Δ)
        → mul Γ (Δ ▸ B) γ (pad B M) ≡ (mul Γ Δ γ M , 𝟘)
mul-pad ∅       Δ B γ M = refl
mul-pad (Γ ▸ C) Δ B γ M =
  trans (cong (λ v → _⊕_ {Δ ▸ B} v (_⊛_ {Δ ▸ B} (snd γ) (M z , 𝟘)))
              (mul-pad Γ Δ B (fst γ) (λ x → M (s x))))
        (cong, refl (*-𝟘 (snd γ)))

-- The identity matrix.
mul-id : ∀ Γ (γ : U Γ) → mul Γ Γ γ only ≡ γ
mul-id ∅       tt = refl
mul-id (Γ ▸ B) γ  =
  trans (cong (λ v → _⊕_ {Γ ▸ B} v (_⊛_ {Γ ▸ B} (snd γ) (zeros Γ , 𝟙)))
              (mul-pad Γ Γ B (fst γ) only))
        (cong, (trans (cong₂ (_⊕_ {Γ}) (mul-id Γ (fst γ)) (⊛-zeros Γ (snd γ))) (⊕-zerosʳ Γ (fst γ)))
               (*-𝟙 (snd γ)))

-- Going under a binder.
mul-ext : ∀ Γ Δ (B : Ty) (γ : U (Γ ▸ B)) (N : Rows (Γ ▸ B) (Δ ▸ B)) (M : Rows Γ Δ)
        → N z ≡ (zeros Δ , 𝟙)
        → (∀ {A} (x : Var Γ A) → _≼ᵥ_ {Δ ▸ B} (N (s x)) (pad B M x))
        → _≼ᵥ_ {Δ ▸ B} (mul (Γ ▸ B) (Δ ▸ B) γ N) (mul Γ Δ (fst γ) M , snd γ)
mul-ext Γ Δ B γ N M ez h =
  ≼ᵥ-trans (Δ ▸ B)
    (⊕-mono (Δ ▸ B) (mul-monoʳ Γ (Δ ▸ B) (fst γ) h)
            (≡→≼ᵥ (Δ ▸ B) (cong (_⊛_ {Δ ▸ B} (snd γ)) ez)))
    (≡→≼ᵥ (Δ ▸ B)
      (trans (cong (λ v → _⊕_ {Δ ▸ B} v (_⊛_ {Δ ▸ B} (snd γ) (zeros Δ , 𝟙)))
                   (mul-pad Γ Δ B (fst γ) M))
             (cong, (trans (cong (_⊕_ {Δ} (mul Γ Δ (fst γ) M)) (⊛-zeros Δ (snd γ)))
                           (⊕-zerosʳ Δ (mul Γ Δ (fst γ) M)))
                    (*-𝟙 (snd γ)))))

-- One step of the main induction for each way usages are combined.
module Steps (Γ Δ : Ctx) (M : Rows Γ Δ) where

  Bound : U Δ → U Γ → Set
  Bound a γ = _≼ᵥ_ {Δ} a (mul Γ Δ γ M)

  step-0 : Bound (zeros Δ) (zeros Γ)
  step-0 = ≡→≼ᵥ Δ (sym (mul-zeros Γ Δ M))

  step-⊕ : ∀ {a b γ δ} → Bound a γ → Bound b δ → Bound (a ⊕ b) (γ ⊕ δ)
  step-⊕ {γ = γ} {δ} p q = ≼ᵥ-trans Δ (⊕-mono Δ p q) (≡→≼ᵥ Δ (sym (mul-⊕ Γ Δ γ δ M)))

  step-⊛ : ∀ q {a γ} → Bound a γ → Bound (q ⊛ a) (q ⊛ γ)
  step-⊛ q {γ = γ} p = ≼ᵥ-trans Δ (⊛-monoʳ Δ q p) (≡→≼ᵥ Δ (sym (mul-⊛ Γ Δ q γ M)))

  step-⊔ : ∀ {a b γ δ} → Bound a γ → Bound b δ → Bound (a ⊔ᵥ b) (γ ⊔ᵥ δ)
  step-⊔ {γ = γ} {δ} p q = ≼ᵥ-trans Δ (⊔ᵥ-mono Δ p q) (mul-⊔ Γ Δ γ δ M)

  step-var : ∀ {A} (x : Var Γ A) → Bound (M x) (only x)
  step-var x = ≡→≼ᵥ Δ (sym (mul-only Δ x M))

------------------------------------------------------------------------
-- Renaming.

Ren : Ctx → Ctx → Set
Ren Γ Δ = ∀ {A} → Var Γ A → Var Δ A

ext : ∀ {Γ Δ B} → Ren Γ Δ → Ren (Γ ▸ B) (Δ ▸ B)
ext ρ z     = z
ext ρ (s x) = s (ρ x)

rename : ∀ {Γ Δ A} → Ren Γ Δ → Tm Γ A → Tm Δ A
rename ρ (var x)       = var (ρ x)
rename ρ (lam t)       = lam (rename (ext ρ) t)
rename ρ (app f a)     = app (rename ρ f) (rename ρ a)
rename ρ tt            = tt
rename ρ true          = true
rename ρ false         = false
rename ρ (if b t e)    = if (rename ρ b) (rename ρ t) (rename ρ e)
rename ρ (pair a b)    = pair (rename ρ a) (rename ρ b)
rename ρ (split r p t) = split r (rename ρ p) (rename (ext (ext ρ)) t)
rename ρ (ua i)        = ua i
rename ρ (transp p t)  = transp (rename ρ p) (rename ρ t)

rowsR : ∀ {Γ Δ} → Ren Γ Δ → Rows Γ Δ
rowsR ρ x = only (ρ x)

underR : ∀ Γ Δ B (γ : U (Γ ▸ B)) (ρ : Ren Γ Δ)
       → _≼ᵥ_ {Δ ▸ B} (mul (Γ ▸ B) (Δ ▸ B) γ (rowsR (ext ρ)))
                      (mul Γ Δ (fst γ) (rowsR ρ) , snd γ)
underR Γ Δ B γ ρ =
  mul-ext Γ Δ B γ (rowsR (ext ρ)) (rowsR ρ) refl (λ x → ≼ᵥ-refl (Δ ▸ B))

rename-use : ∀ {Γ Δ A} (ρ : Ren Γ Δ) (t : Tm Γ A)
           → _≼ᵥ_ {Δ} (use (rename ρ t)) (mul Γ Δ (use t) (rowsR ρ))

-- Usage of a renamed body, last column split off.
bodyR : ∀ {Γ Δ B A} (ρ : Ren Γ Δ) (t : Tm (Γ ▸ B) A)
      → _≼ᵥ_ {Δ ▸ B} (use (rename (ext ρ) t)) (mul Γ Δ (fst (use t)) (rowsR ρ) , snd (use t))
bodyR {Γ} {Δ} {B} ρ t = ≼ᵥ-trans (Δ ▸ B) (rename-use (ext ρ) t) (underR Γ Δ B (use t) ρ)

bodyR2 : ∀ {Γ Δ C D A} (ρ : Ren Γ Δ) (t : Tm ((Γ ▸ C) ▸ D) A)
       → _≼ᵥ_ {(Δ ▸ C) ▸ D} (use (rename (ext (ext ρ)) t))
              ((mul Γ Δ (fst (fst (use t))) (rowsR ρ) , snd (fst (use t))) , snd (use t))
bodyR2 {Γ} {Δ} {C} {D} ρ t =
  ≼ᵥ-trans ((Δ ▸ C) ▸ D) (bodyR (ext ρ) t) (underR Γ Δ C (fst (use t)) ρ , ≼-refl)

rename-use {Γ} {Δ} ρ (var x) = Steps.step-var Γ Δ (rowsR ρ) x
rename-use ρ (lam t) = fst (bodyR ρ t)
rename-use {Γ} {Δ} ρ (app {q = q} f a) =
  Steps.step-⊕ Γ Δ (rowsR ρ) (rename-use ρ f) (Steps.step-⊛ Γ Δ (rowsR ρ) q (rename-use ρ a))
rename-use {Γ} {Δ} ρ tt = Steps.step-0 Γ Δ (rowsR ρ)
rename-use {Γ} {Δ} ρ true = Steps.step-0 Γ Δ (rowsR ρ)
rename-use {Γ} {Δ} ρ false = Steps.step-0 Γ Δ (rowsR ρ)
rename-use {Γ} {Δ} ρ (if b t e) =
  Steps.step-⊕ Γ Δ (rowsR ρ) (rename-use ρ b)
    (Steps.step-⊔ Γ Δ (rowsR ρ) (rename-use ρ t) (rename-use ρ e))
rename-use {Γ} {Δ} ρ (pair a b) = Steps.step-⊕ Γ Δ (rowsR ρ) (rename-use ρ a) (rename-use ρ b)
rename-use {Γ} {Δ} ρ (split r p t) =
  Steps.step-⊕ Γ Δ (rowsR ρ) (Steps.step-⊛ Γ Δ (rowsR ρ) r (rename-use ρ p))
    (fst (fst (bodyR2 ρ t)))
rename-use {Γ} {Δ} ρ (ua i) = Steps.step-0 Γ Δ (rowsR ρ)
rename-use {Γ} {Δ} ρ (transp p t) = Steps.step-⊕ Γ Δ (rowsR ρ) (rename-use ρ p) (rename-use ρ t)

rename-WG : ∀ {Γ Δ A} (ρ : Ren Γ Δ) (t : Tm Γ A) → WG t → WG (rename ρ t)
rename-WG ρ (var x) wg = tt
rename-WG ρ (lam t) wg = rename-WG (ext ρ) t (fst wg) , ≼-trans (snd (bodyR ρ t)) (snd wg)
rename-WG ρ (app f a) wg = rename-WG ρ f (fst wg) , rename-WG ρ a (snd wg)
rename-WG ρ tt wg = tt
rename-WG ρ true wg = tt
rename-WG ρ false wg = tt
rename-WG ρ (if b t e) wg =
  rename-WG ρ b (fst wg) , (rename-WG ρ t (fst (snd wg)) , rename-WG ρ e (snd (snd wg)))
rename-WG ρ (pair a b) wg = rename-WG ρ a (fst wg) , rename-WG ρ b (snd wg)
rename-WG ρ (split r p t) wg =
  (rename-WG ρ p (fst (fst wg)) , rename-WG (ext (ext ρ)) t (snd (fst wg))) ,
  ( ≼-trans (snd (fst (bodyR2 ρ t))) (fst (snd wg))
  , ≼-trans (snd (bodyR2 ρ t)) (snd (snd wg)) )
rename-WG ρ (ua i) wg = tt
rename-WG ρ (transp p t) wg = rename-WG ρ p (fst wg) , rename-WG ρ t (snd wg)

-- Weakening adds a 0.
weak-use : ∀ {Δ A} B (u : Tm Δ A) → _≼ᵥ_ {Δ ▸ B} (use (rename (λ x → s {B = B} x) u)) (use u , 𝟘)
weak-use {Δ} B u =
  ≼ᵥ-trans (Δ ▸ B) (rename-use (λ x → s x) u)
    (≡→≼ᵥ (Δ ▸ B) (trans (mul-pad Δ Δ B (use u) only) (cong (_, 𝟘) (mul-id Δ (use u)))))

------------------------------------------------------------------------
-- Substitution.

Sub : Ctx → Ctx → Set
Sub Γ Δ = ∀ {A} → Var Γ A → Tm Δ A

exts : ∀ {Γ Δ B} → Sub Γ Δ → Sub (Γ ▸ B) (Δ ▸ B)
exts σ z     = var z
exts σ (s x) = rename (λ y → s y) (σ x)

subst : ∀ {Γ Δ A} → Sub Γ Δ → Tm Γ A → Tm Δ A
subst σ (var x)       = σ x
subst σ (lam t)       = lam (subst (exts σ) t)
subst σ (app f a)     = app (subst σ f) (subst σ a)
subst σ tt            = tt
subst σ true          = true
subst σ false         = false
subst σ (if b t e)    = if (subst σ b) (subst σ t) (subst σ e)
subst σ (pair a b)    = pair (subst σ a) (subst σ b)
subst σ (split r p t) = split r (subst σ p) (subst (exts (exts σ)) t)
subst σ (ua i)        = ua i
subst σ (transp p t)  = transp (subst σ p) (subst σ t)

rowsS : ∀ {Γ Δ} → Sub Γ Δ → Rows Γ Δ
rowsS σ x = use (σ x)

underS : ∀ Γ Δ B (γ : U (Γ ▸ B)) (σ : Sub Γ Δ)
       → _≼ᵥ_ {Δ ▸ B} (mul (Γ ▸ B) (Δ ▸ B) γ (rowsS (exts σ)))
                      (mul Γ Δ (fst γ) (rowsS σ) , snd γ)
underS Γ Δ B γ σ =
  mul-ext Γ Δ B γ (rowsS (exts σ)) (rowsS σ) refl (λ x → weak-use B (σ x))

subst-use : ∀ {Γ Δ A} (σ : Sub Γ Δ) (t : Tm Γ A)
          → _≼ᵥ_ {Δ} (use (subst σ t)) (mul Γ Δ (use t) (rowsS σ))

bodyS : ∀ {Γ Δ B A} (σ : Sub Γ Δ) (t : Tm (Γ ▸ B) A)
      → _≼ᵥ_ {Δ ▸ B} (use (subst (exts σ) t)) (mul Γ Δ (fst (use t)) (rowsS σ) , snd (use t))
bodyS {Γ} {Δ} {B} σ t = ≼ᵥ-trans (Δ ▸ B) (subst-use (exts σ) t) (underS Γ Δ B (use t) σ)

bodyS2 : ∀ {Γ Δ C D A} (σ : Sub Γ Δ) (t : Tm ((Γ ▸ C) ▸ D) A)
       → _≼ᵥ_ {(Δ ▸ C) ▸ D} (use (subst (exts (exts σ)) t))
              ((mul Γ Δ (fst (fst (use t))) (rowsS σ) , snd (fst (use t))) , snd (use t))
bodyS2 {Γ} {Δ} {C} {D} σ t =
  ≼ᵥ-trans ((Δ ▸ C) ▸ D) (bodyS (exts σ) t) (underS Γ Δ C (fst (use t)) σ , ≼-refl)

subst-use {Γ} {Δ} σ (var x) = Steps.step-var Γ Δ (rowsS σ) x
subst-use σ (lam t) = fst (bodyS σ t)
subst-use {Γ} {Δ} σ (app {q = q} f a) =
  Steps.step-⊕ Γ Δ (rowsS σ) (subst-use σ f) (Steps.step-⊛ Γ Δ (rowsS σ) q (subst-use σ a))
subst-use {Γ} {Δ} σ tt = Steps.step-0 Γ Δ (rowsS σ)
subst-use {Γ} {Δ} σ true = Steps.step-0 Γ Δ (rowsS σ)
subst-use {Γ} {Δ} σ false = Steps.step-0 Γ Δ (rowsS σ)
subst-use {Γ} {Δ} σ (if b t e) =
  Steps.step-⊕ Γ Δ (rowsS σ) (subst-use σ b)
    (Steps.step-⊔ Γ Δ (rowsS σ) (subst-use σ t) (subst-use σ e))
subst-use {Γ} {Δ} σ (pair a b) = Steps.step-⊕ Γ Δ (rowsS σ) (subst-use σ a) (subst-use σ b)
subst-use {Γ} {Δ} σ (split r p t) =
  Steps.step-⊕ Γ Δ (rowsS σ) (Steps.step-⊛ Γ Δ (rowsS σ) r (subst-use σ p))
    (fst (fst (bodyS2 σ t)))
subst-use {Γ} {Δ} σ (ua i) = Steps.step-0 Γ Δ (rowsS σ)
subst-use {Γ} {Δ} σ (transp p t) = Steps.step-⊕ Γ Δ (rowsS σ) (subst-use σ p) (subst-use σ t)

WGs : ∀ {Γ Δ} → Sub Γ Δ → Set
WGs {Γ} σ = ∀ {A} (x : Var Γ A) → WG (σ x)

exts-WG : ∀ {Γ Δ B} (σ : Sub Γ Δ) → WGs σ → WGs (exts {B = B} σ)
exts-WG σ w z     = tt
exts-WG σ w (s x) = rename-WG (λ y → s y) (σ x) (w x)

subst-WG : ∀ {Γ Δ A} (σ : Sub Γ Δ) (t : Tm Γ A) → WG t → WGs σ → WG (subst σ t)
subst-WG σ (var x) wg w = w x
subst-WG σ (lam t) wg w =
  subst-WG (exts σ) t (fst wg) (exts-WG σ w) , ≼-trans (snd (bodyS σ t)) (snd wg)
subst-WG σ (app f a) wg w = subst-WG σ f (fst wg) w , subst-WG σ a (snd wg) w
subst-WG σ tt wg w = tt
subst-WG σ true wg w = tt
subst-WG σ false wg w = tt
subst-WG σ (if b t e) wg w =
  subst-WG σ b (fst wg) w , (subst-WG σ t (fst (snd wg)) w , subst-WG σ e (snd (snd wg)) w)
subst-WG σ (pair a b) wg w = subst-WG σ a (fst wg) w , subst-WG σ b (snd wg) w
subst-WG σ (split r p t) wg w =
  ( subst-WG σ p (fst (fst wg)) w
  , subst-WG (exts (exts σ)) t (snd (fst wg)) (exts-WG (exts σ) (exts-WG σ w)) ) ,
  ( ≼-trans (snd (fst (bodyS2 σ t))) (fst (snd wg))
  , ≼-trans (snd (bodyS2 σ t)) (snd (snd wg)) )
subst-WG σ (ua i) wg w = tt
subst-WG σ (transp p t) wg w = subst-WG σ p (fst wg) w , subst-WG σ t (snd wg) w

------------------------------------------------------------------------
-- Substituting for the last variable: the usage arithmetic in one line.

one : ∀ {Γ B} → Tm Γ B → Sub (Γ ▸ B) Γ
one u z     = u
one u (s x) = var x

_[_] : ∀ {Γ B A} → Tm (Γ ▸ B) A → Tm Γ B → Tm Γ A
t [ u ] = subst (one u) t

subst1-use : ∀ {Γ B A} (t : Tm (Γ ▸ B) A) (u : Tm Γ B)
           → _≼ᵥ_ {Γ} (use (t [ u ])) (fst (use t) ⊕ snd (use t) ⊛ use u)
subst1-use {Γ} t u =
  ≼ᵥ-trans Γ (subst-use (one u) t)
    (≡→≼ᵥ Γ (cong (λ v → _⊕_ {Γ} v (snd (use t) ⊛ use u)) (mul-id Γ (fst (use t)))))

subst1-WG : ∀ {Γ B A} (t : Tm (Γ ▸ B) A) (u : Tm Γ B) → WG t → WG u → WG (t [ u ])
subst1-WG t u wt wu = subst-WG (one u) t wt (λ { z → wu ; (s x) → tt })

-- Example: (transp p x)[ true / x ] uses p once.
example-subst : use (transp-term [ true ]) ≡ (tt , 𝟙)
example-subst = refl
