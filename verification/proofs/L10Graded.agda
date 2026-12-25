-- SPDX-License-Identifier: CC-BY-SA-4.0
--
-- L10Graded: a small graded calculus (simply typed, no dependency) with
--   * usages from the semiring 0 / 1 / ω,
--   * variables, graded functions, pairs, booleans, unit,
--   * a closed universe of codes (bool, unit, ⊗),
--   * an identity former `Id c d` on codes, read as isomorphism, with
--     a `ua` rule for a syntactic class of isomorphisms and `transp`.
--
-- Checked here (nothing assumed, no function extensionality):
--   * `fund`                 : graded typing is sound for a relational
--                              reading: environments that agree wherever
--                              the usage is not 0 give related results;
--   * `grade0-irrelevant`    : a variable of usage 0 cannot affect a
--                              result of data type;
--   * `transp-ua-unfolds`    : transport along `ua i` is the forward map
--                              of i (holds by unfolding the model);
--   * `id-not-unique`        : closed proofs of `Id bool bool` are not all
--                              equal in the model, and the calculus itself
--                              tells two of them apart;
--   * `no-erased-transport`  : no well-graded term that uses the identity
--                              proof at usage 0 computes transport.
--
-- Known already, not new: graded/quantitative type theories and their
-- erasure soundness (McBride 2016; Atkey 2018; Abel, Danielsson and
-- Eriksson 2023, mechanised in Agda, with dependent types); linear type
-- formers alongside univalence (Schreiber 2014; Lundfall 2018; Riley 2022).
-- This file is a small worked instance, not a new theory.
--
-- Check:  agda verification/proofs/L10Graded.agda
{-# OPTIONS --safe --without-K #-}
module L10Graded where

open import L10Wall
  using ( _≡_; refl; sym; trans; cong; Bool; true; false; ⊥; Iso; notIso; idIso
        ; true≢false; Unit; tt; _×_; _,_; Code; bool; unit; _⊗_; El )
open import L10Model using (symIso; transIso; cong,)
open Iso
open _×_

------------------------------------------------------------------------
-- Usages.

data Q : Set where
  𝟘 𝟙 ω : Q

infixl 6 _+_ _⊔_
infixl 7 _*_
infix  4 _≼_

_+_ : Q → Q → Q
𝟘 + q = q
𝟙 + 𝟘 = 𝟙
𝟙 + 𝟙 = ω
𝟙 + ω = ω
ω + q = ω

_*_ : Q → Q → Q
𝟘 * q = 𝟘
𝟙 * q = q
ω * 𝟘 = 𝟘
ω * 𝟙 = ω
ω * ω = ω

-- 0 and 1 are both below ω and are not comparable with each other.
data _≼_ : Q → Q → Set where
  ≼-refl : ∀ {q} → q ≼ q
  ≼-ω    : ∀ {q} → q ≼ ω

-- Least upper bound, used for the two branches of a conditional.
_⊔_ : Q → Q → Q
𝟘 ⊔ 𝟘 = 𝟘
𝟘 ⊔ 𝟙 = ω
𝟘 ⊔ ω = ω
𝟙 ⊔ 𝟘 = ω
𝟙 ⊔ 𝟙 = 𝟙
𝟙 ⊔ ω = ω
ω ⊔ q = ω

------------------------------------------------------------------------
-- Types, contexts, variables.

infixr 5 _⇒[_]_
infixl 4 _▸_

data Ty : Set where
  Dat     : Code → Ty                 -- data of a code
  _⇒[_]_  : Ty → Q → Ty → Ty          -- function using its argument at a usage
  Id      : Code → Code → Ty          -- identity of codes

data Ctx : Set where
  ∅   : Ctx
  _▸_ : Ctx → Ty → Ctx

data Var : Ctx → Ty → Set where
  z : ∀ {Γ A} → Var (Γ ▸ A) A
  s : ∀ {Γ A B} → Var Γ A → Var (Γ ▸ B) A

------------------------------------------------------------------------
-- A syntactic class of isomorphisms between codes (what `ua` accepts).
-- It is not claimed to contain every isomorphism.

data IsoS : Code → Code → Set where
  idI   : ∀ {c} → IsoS c c
  symI  : ∀ {c d} → IsoS c d → IsoS d c
  _∘I_  : ∀ {c d e} → IsoS c d → IsoS d e → IsoS c e
  notI  : IsoS bool bool
  swapI : ∀ {c d} → IsoS (c ⊗ d) (d ⊗ c)
  parI  : ∀ {c c′ d d′} → IsoS c c′ → IsoS d d′ → IsoS (c ⊗ d) (c′ ⊗ d′)
  condI : ∀ {d d′} → IsoS d d′ → IsoS d d′ → IsoS (bool ⊗ d) (bool ⊗ d′)

------------------------------------------------------------------------
-- Terms: well scoped and well typed by construction.

data Tm (Γ : Ctx) : Ty → Set where
  var    : ∀ {A} → Var Γ A → Tm Γ A
  lam    : ∀ {A B q} → Tm (Γ ▸ A) B → Tm Γ (A ⇒[ q ] B)
  app    : ∀ {A B q} → Tm Γ (A ⇒[ q ] B) → Tm Γ A → Tm Γ B
  tt     : Tm Γ (Dat unit)
  true   : Tm Γ (Dat bool)
  false  : Tm Γ (Dat bool)
  if     : ∀ {A} → Tm Γ (Dat bool) → Tm Γ A → Tm Γ A → Tm Γ A
  pair   : ∀ {c d} → Tm Γ (Dat c) → Tm Γ (Dat d) → Tm Γ (Dat (c ⊗ d))
  -- let (x , y) = p in t, the pair being used at usage r
  split  : ∀ {c d A} → Q → Tm Γ (Dat (c ⊗ d)) → Tm ((Γ ▸ Dat c) ▸ Dat d) A → Tm Γ A
  ua     : ∀ {c d} → IsoS c d → Tm Γ (Id c d)
  transp : ∀ {c d} → Tm Γ (Id c d) → Tm Γ (Dat c) → Tm Γ (Dat d)

------------------------------------------------------------------------
-- Usage vectors and the usage of a term.

U : Ctx → Set
U ∅       = Unit
U (Γ ▸ A) = U Γ × Q

zeros : ∀ Γ → U Γ
zeros ∅       = tt
zeros (Γ ▸ A) = zeros Γ , 𝟘

infixl 6 _⊕_ _⊔ᵥ_
infixl 7 _⊛_

_⊕_ : ∀ {Γ} → U Γ → U Γ → U Γ
_⊕_ {∅}     _ _ = tt
_⊕_ {Γ ▸ A} γ δ = (fst γ ⊕ fst δ) , (snd γ + snd δ)

_⊔ᵥ_ : ∀ {Γ} → U Γ → U Γ → U Γ
_⊔ᵥ_ {∅}     _ _ = tt
_⊔ᵥ_ {Γ ▸ A} γ δ = (fst γ ⊔ᵥ fst δ) , (snd γ ⊔ snd δ)

_⊛_ : ∀ {Γ} → Q → U Γ → U Γ
_⊛_ {∅}     q _ = tt
_⊛_ {Γ ▸ A} q γ = (q ⊛ fst γ) , (q * snd γ)

only : ∀ {Γ A} → Var Γ A → U Γ
only {Γ ▸ A} z     = zeros Γ , 𝟙
only         (s x) = only x , 𝟘

use : ∀ {Γ A} → Tm Γ A → U Γ
use (var x)         = only x
use (lam t)         = fst (use t)
use (app {q = q} f a) = use f ⊕ q ⊛ use a
use {Γ} tt          = zeros Γ
use {Γ} true        = zeros Γ
use {Γ} false       = zeros Γ
use (if b t e)      = use b ⊕ (use t ⊔ᵥ use e)
use (pair a b)      = use a ⊕ use b
use (split r p t)   = r ⊛ use p ⊕ fst (fst (use t))
use {Γ} (ua i)      = zeros Γ
use (transp p t)    = use p ⊕ use t

-- Well graded: every binder's declared usage bounds the actual one.
WG : ∀ {Γ A} → Tm Γ A → Set
WG (var x)           = Unit
WG (lam {q = q} t)   = WG t × (snd (use t) ≼ q)
WG (app f a)         = WG f × WG a
WG tt                = Unit
WG true              = Unit
WG false             = Unit
WG (if b t e)        = WG b × (WG t × WG e)
WG (pair a b)        = WG a × WG b
WG (split r p t)     = (WG p × WG t) × ((snd (fst (use t)) ≼ r) × (snd (use t) ≼ r))
WG (ua i)            = Unit
WG (transp p t)      = WG p × WG t

------------------------------------------------------------------------
-- The model: sets and functions; `Id c d` is isomorphism of meanings.

swapIso : ∀ {A B} → Iso (A × B) (B × A)
swapIso = record { to = λ p → snd p , fst p ; from = λ p → snd p , fst p
                 ; from-to = λ _ → refl ; to-from = λ _ → refl }

parIso : ∀ {A A′ B B′} → Iso A A′ → Iso B B′ → Iso (A × B) (A′ × B′)
parIso i j = record
  { to      = λ p → to i (fst p) , to j (snd p)
  ; from    = λ p → from i (fst p) , from j (snd p)
  ; from-to = λ p → cong, (from-to i (fst p)) (from-to j (snd p))
  ; to-from = λ p → cong, (to-from i (fst p)) (to-from j (snd p))
  }

cnd : ∀ {A B : Set} → (A → B) → (A → B) → Bool → A → Bool × B
cnd f g true  x = true , f x
cnd f g false x = false , g x

condIso : ∀ {A B} → Iso A B → Iso A B → Iso (Bool × A) (Bool × B)
condIso {A} {B} i j = record
  { to      = λ p → cnd (to i) (to j) (fst p) (snd p)
  ; from    = λ p → cnd (from i) (from j) (fst p) (snd p)
  ; from-to = λ p → ft (fst p) (snd p)
  ; to-from = λ p → tf (fst p) (snd p)
  }
  where
  ft : ∀ b x → cnd (from i) (from j) (fst (cnd (to i) (to j) b x)) (snd (cnd (to i) (to j) b x)) ≡ (b , x)
  ft true  x = cong (true ,_) (from-to i x)
  ft false x = cong (false ,_) (from-to j x)
  tf : ∀ b y → cnd (to i) (to j) (fst (cnd (from i) (from j) b y)) (snd (cnd (from i) (from j) b y)) ≡ (b , y)
  tf true  y = cong (true ,_) (to-from i y)
  tf false y = cong (false ,_) (to-from j y)

⟦_⟧I : ∀ {c d} → IsoS c d → Iso (El c) (El d)
⟦ idI ⟧I       = idIso
⟦ symI i ⟧I    = symIso ⟦ i ⟧I
⟦ i ∘I j ⟧I    = transIso ⟦ i ⟧I ⟦ j ⟧I
⟦ notI ⟧I      = notIso
⟦ swapI ⟧I     = swapIso
⟦ parI i j ⟧I  = parIso ⟦ i ⟧I ⟦ j ⟧I
⟦ condI i j ⟧I = condIso ⟦ i ⟧I ⟦ j ⟧I

⟦_⟧T : Ty → Set
⟦ Dat c ⟧T        = El c
⟦ A ⇒[ q ] B ⟧T   = ⟦ A ⟧T → ⟦ B ⟧T
⟦ Id c d ⟧T       = Iso (El c) (El d)

Env : Ctx → Set
Env ∅       = Unit
Env (Γ ▸ A) = Env Γ × ⟦ A ⟧T

look : ∀ {Γ A} → Var Γ A → Env Γ → ⟦ A ⟧T
look z     ρ = snd ρ
look (s x) ρ = look x (fst ρ)

ite : ∀ {X : Set} → Bool → X → X → X
ite true  t e = t
ite false t e = e

⟦_⟧ : ∀ {Γ A} → Tm Γ A → Env Γ → ⟦ A ⟧T
⟦ var x ⟧       ρ = look x ρ
⟦ lam t ⟧       ρ = λ a → ⟦ t ⟧ (ρ , a)
⟦ app f a ⟧     ρ = ⟦ f ⟧ ρ (⟦ a ⟧ ρ)
⟦ tt ⟧          ρ = tt
⟦ true ⟧        ρ = true
⟦ false ⟧       ρ = false
⟦ if b t e ⟧    ρ = ite (⟦ b ⟧ ρ) (⟦ t ⟧ ρ) (⟦ e ⟧ ρ)
⟦ pair a b ⟧    ρ = ⟦ a ⟧ ρ , ⟦ b ⟧ ρ
⟦ split r p t ⟧ ρ = ⟦ t ⟧ ((ρ , fst (⟦ p ⟧ ρ)) , snd (⟦ p ⟧ ρ))
⟦ ua i ⟧        ρ = ⟦ i ⟧I
⟦ transp p t ⟧  ρ = to (⟦ p ⟧ ρ) (⟦ t ⟧ ρ)

------------------------------------------------------------------------
-- The relational reading.  `G q X`: nothing is asked at usage 0.

G : Q → Set → Set
G 𝟘 X = Unit
G 𝟙 X = X
G ω X = X

R : (A : Ty) → ⟦ A ⟧T → ⟦ A ⟧T → Set
R (Dat c)        a a′ = a ≡ a′
R (A ⇒[ q ] B)   f f′ = ∀ a a′ → G q (R A a a′) → R B (f a) (f′ a′)
R (Id c d)       e e′ = e ≡ e′

RE : (Γ : Ctx) → U Γ → Env Γ → Env Γ → Set
RE ∅       γ ρ ρ′ = Unit
RE (Γ ▸ A) γ ρ ρ′ = RE Γ (fst γ) (fst ρ) (fst ρ′) × G (snd γ) (R A (snd ρ) (snd ρ′))

G-weak : ∀ q {X} → X → G q X
G-weak 𝟘 x = tt
G-weak 𝟙 x = x
G-weak ω x = x

G-map : ∀ q {X Y} → (X → Y) → G q X → G q Y
G-map 𝟘 f x = tt
G-map 𝟙 f x = f x
G-map ω f x = f x

G-≼ : ∀ {g q X} → g ≼ q → G q X → G g X
G-≼ ≼-refl      x = x
G-≼ (≼-ω {g})   x = G-weak g x

G-+l : ∀ g h {X} → G (g + h) X → G g X
G-+l 𝟘 h x = tt
G-+l 𝟙 𝟘 x = x
G-+l 𝟙 𝟙 x = x
G-+l 𝟙 ω x = x
G-+l ω h x = x

G-+r : ∀ g h {X} → G (g + h) X → G h X
G-+r 𝟘 h x = x
G-+r 𝟙 𝟘 x = tt
G-+r 𝟙 𝟙 x = x
G-+r 𝟙 ω x = x
G-+r ω 𝟘 x = tt
G-+r ω 𝟙 x = x
G-+r ω ω x = x

G-⊔l : ∀ g h {X} → G (g ⊔ h) X → G g X
G-⊔l 𝟘 h x = tt
G-⊔l 𝟙 𝟘 x = x
G-⊔l 𝟙 𝟙 x = x
G-⊔l 𝟙 ω x = x
G-⊔l ω h x = x

G-⊔r : ∀ g h {X} → G (g ⊔ h) X → G h X
G-⊔r g 𝟘 x = tt
G-⊔r 𝟘 𝟙 x = x
G-⊔r 𝟙 𝟙 x = x
G-⊔r ω 𝟙 x = x
G-⊔r 𝟘 ω x = x
G-⊔r 𝟙 ω x = x
G-⊔r ω ω x = x

G-*ω : ∀ g {X} → G (ω * g) X → G g X
G-*ω 𝟘 x = tt
G-*ω 𝟙 x = x
G-*ω ω x = x

RE-⊕l : ∀ Γ {γ δ ρ ρ′} → RE Γ (γ ⊕ δ) ρ ρ′ → RE Γ γ ρ ρ′
RE-⊕l ∅       re = tt
RE-⊕l (Γ ▸ A) {γ} {δ} re = RE-⊕l Γ (fst re) , G-+l (snd γ) (snd δ) (snd re)

RE-⊕r : ∀ Γ {γ δ ρ ρ′} → RE Γ (γ ⊕ δ) ρ ρ′ → RE Γ δ ρ ρ′
RE-⊕r ∅       re = tt
RE-⊕r (Γ ▸ A) {γ} {δ} re = RE-⊕r Γ (fst re) , G-+r (snd γ) (snd δ) (snd re)

RE-⊔l : ∀ Γ {γ δ ρ ρ′} → RE Γ (γ ⊔ᵥ δ) ρ ρ′ → RE Γ γ ρ ρ′
RE-⊔l ∅       re = tt
RE-⊔l (Γ ▸ A) {γ} {δ} re = RE-⊔l Γ (fst re) , G-⊔l (snd γ) (snd δ) (snd re)

RE-⊔r : ∀ Γ {γ δ ρ ρ′} → RE Γ (γ ⊔ᵥ δ) ρ ρ′ → RE Γ δ ρ ρ′
RE-⊔r ∅       re = tt
RE-⊔r (Γ ▸ A) {γ} {δ} re = RE-⊔r Γ (fst re) , G-⊔r (snd γ) (snd δ) (snd re)

RE-⊛𝟙 : ∀ Γ {γ ρ ρ′} → RE Γ (𝟙 ⊛ γ) ρ ρ′ → RE Γ γ ρ ρ′
RE-⊛𝟙 ∅       re = tt
RE-⊛𝟙 (Γ ▸ A) re = RE-⊛𝟙 Γ (fst re) , snd re

RE-⊛ω : ∀ Γ {γ ρ ρ′} → RE Γ (ω ⊛ γ) ρ ρ′ → RE Γ γ ρ ρ′
RE-⊛ω ∅       re = tt
RE-⊛ω (Γ ▸ A) {γ} re = RE-⊛ω Γ (fst re) , G-*ω (snd γ) (snd re)

-- If the scaled usage is respected then, unless the scale is 0, so is
-- the unscaled one.
G-arg : ∀ q Γ {γ ρ ρ′} {X : Set} → RE Γ (q ⊛ γ) ρ ρ′ → (RE Γ γ ρ ρ′ → X) → G q X
G-arg 𝟘 Γ re k = tt
G-arg 𝟙 Γ re k = k (RE-⊛𝟙 Γ re)
G-arg ω Γ re k = k (RE-⊛ω Γ re)

RE-var : ∀ {Γ A} (x : Var Γ A) {ρ ρ′} → RE Γ (only x) ρ ρ′ → R A (look x ρ) (look x ρ′)
RE-var z     re = snd re
RE-var (s x) re = RE-var x (fst re)

ite-R : ∀ A {b b′ : Bool} {t t′ e e′ : ⟦ A ⟧T}
      → b ≡ b′ → R A t t′ → R A e e′ → R A (ite b t e) (ite b′ t′ e′)
ite-R A {true}  refl rt re = rt
ite-R A {false} refl rt re = re

to-cong : ∀ {X Y : Set} {e e′ : Iso X Y} {x x′ : X} → e ≡ e′ → x ≡ x′ → to e x ≡ to e′ x′
to-cong refl refl = refl

-- Soundness of graded typing (the fundamental lemma).
fund : ∀ {Γ A} (t : Tm Γ A) → WG t → ∀ {ρ ρ′} → RE Γ (use t) ρ ρ′ → R A (⟦ t ⟧ ρ) (⟦ t ⟧ ρ′)
fund (var x) wg re = RE-var x re
fund {Γ} (lam {q = q} t) wg re = λ a a′ r → fund t (fst wg) (re , G-≼ (snd wg) r)
fund {Γ} (app {q = q} f a) wg re =
  fund f (fst wg) (RE-⊕l Γ re) _ _
       (G-arg q Γ (RE-⊕r Γ {γ = use f} re) (λ re′ → fund a (snd wg) re′))
fund tt wg re = refl
fund true wg re = refl
fund false wg re = refl
fund {Γ} {A} (if b t e) wg re =
  ite-R A (fund b (fst wg) (RE-⊕l Γ re))
          (fund t (fst (snd wg)) (RE-⊔l Γ (RE-⊕r Γ {γ = use b} re)))
          (fund e (snd (snd wg)) (RE-⊔r Γ {γ = use t} (RE-⊕r Γ {γ = use b} re)))
fund {Γ} (pair a b) wg re =
  cong, (fund a (fst wg) (RE-⊕l Γ re)) (fund b (snd wg) (RE-⊕r Γ {γ = use a} re))
fund {Γ} (split r p t) wg {ρ} {ρ′} re =
  fund t (snd (fst wg))
       ( ( RE-⊕r Γ {γ = r ⊛ use p} re
         , G-≼ (fst (snd wg)) (G-map r (cong fst) pp) )
       , G-≼ (snd (snd wg)) (G-map r (cong snd) pp) )
  where
  pp : G r (⟦ p ⟧ ρ ≡ ⟦ p ⟧ ρ′)
  pp = G-arg r Γ (RE-⊕l Γ re) (λ re′ → fund p (fst (fst wg)) re′)
fund (ua i) wg re = refl
fund {Γ} (transp p t) wg re =
  to-cong (fund p (fst wg) (RE-⊕l Γ re)) (fund t (snd wg) (RE-⊕r Γ {γ = use p} re))

------------------------------------------------------------------------
-- (c) A variable of usage 0 cannot affect a result of data type.

G-zero : ∀ {q X} → q ≡ 𝟘 → G q X
G-zero refl = tt

grade0-irrelevant : ∀ {A c} (t : Tm (∅ ▸ A) (Dat c)) → WG t → snd (use t) ≡ 𝟘
                  → ∀ a a′ → ⟦ t ⟧ (tt , a) ≡ ⟦ t ⟧ (tt , a′)
grade0-irrelevant t wg q0 a a′ = fund t wg (tt , G-zero q0)

------------------------------------------------------------------------
-- (a) Transport along `ua i` is the forward map of i.  This holds by
-- unfolding the model; it is recorded, not claimed as a deep result.

Id-unfolds : ∀ c d → ⟦ Id c d ⟧T ≡ Iso (El c) (El d)
Id-unfolds c d = refl

transp-ua-unfolds : ∀ {Γ c d} (i : IsoS c d) (t : Tm Γ (Dat c)) ρ
                  → ⟦ transp (ua i) t ⟧ ρ ≡ to ⟦ i ⟧I (⟦ t ⟧ ρ)
transp-ua-unfolds i t ρ = refl

-- Transport is well graded and uses both the proof and the value once.
transp-term : Tm ((∅ ▸ Id bool bool) ▸ Dat bool) (Dat bool)
transp-term = transp (var (s z)) (var z)

transp-term-use : use transp-term ≡ ((tt , 𝟙) , 𝟙)
transp-term-use = refl

------------------------------------------------------------------------
-- (b) Identity proofs are not unique.

closed : ∀ {A} → Tm ∅ A → ⟦ A ⟧T
closed t = ⟦ t ⟧ tt

-- The calculus tells `ua idI` and `ua notI` apart by a closed program.
tell-apart-id : closed (transp (ua idI) true) ≡ true
tell-apart-id = refl

tell-apart-not : closed (transp (ua notI) true) ≡ false
tell-apart-not = refl

id-not-unique : ((p q : Tm ∅ (Id bool bool)) → ⟦ p ⟧ tt ≡ ⟦ q ⟧ tt) → ⊥
id-not-unique h = true≢false (cong (λ e → to e true) (h (ua idI) (ua notI)))

------------------------------------------------------------------------
-- What usage adds: under this reading an identity proof is data.  No
-- well-graded term that uses the proof at usage 0 computes transport.

no-erased-transport :
  (t : Tm ((∅ ▸ Id bool bool) ▸ Dat bool) (Dat bool)) → WG t
  → snd (fst (use t)) ≡ 𝟘
  → ((e : Iso Bool Bool) (x : Bool) → ⟦ t ⟧ ((tt , e) , x) ≡ to e x)
  → ⊥
no-erased-transport t wg q0 h =
  true≢false (trans (sym (h idIso true))
             (trans (fund t wg ((tt , G-zero q0) , G-weak (snd (use t)) refl))
                    (h notIso true)))

------------------------------------------------------------------------
-- Well-gradedness is a real restriction.

-- λ x. x cannot be given usage 0.
id-not-erasable : ∀ {A} → WG (lam {∅} {A} {A} {𝟘} (var z)) → ⊥
id-not-erasable (_ , ())

-- λ p. λ x. transp p x cannot bind the proof p at usage 0.
erased-transp-not-WG :
  WG (lam {∅} {Id bool bool} {Dat bool ⇒[ 𝟙 ] Dat bool} {𝟘} (lam (transp (var (s z)) (var z)))) → ⊥
erased-transp-not-WG (_ , ())

-- At usage 1 it is well graded.
linear-transp-WG :
  WG (lam {∅} {Id bool bool} {Dat bool ⇒[ 𝟙 ] Dat bool} {𝟙} (lam (transp (var (s z)) (var z))))
linear-transp-WG = ((tt , tt) , ≼-refl) , ≼-refl
