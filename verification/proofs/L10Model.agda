-- SPDX-License-Identifier: CC-BY-SA-4.0
--
-- One small model in which isomorphism-as-identity and usage counts
-- sit side by side.  Scope: the closed universe `Code` of L10Wall only.
-- Check:  agda verification/proofs/L10Model.agda   (needs L10Wall.agda)
-- Nothing is assumed; no function extensionality is used.
{-# OPTIONS --safe --without-K #-}
module L10Model where

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _*_)
open import L10Wall
open Iso

------------------------------------------------------------------------
-- (1) ≈ is an equivalence relation; its laws hold pointwise.

symIso : ∀ {A B} → Iso A B → Iso B A
symIso e = record { to = from e ; from = to e ; from-to = to-from e ; to-from = from-to e }

transIso : ∀ {A B C} → Iso A B → Iso B C → Iso A C
transIso e f = record
  { to      = λ x → to f (to e x)
  ; from    = λ z → from e (from f z)
  ; from-to = λ x → trans (cong (from e) (from-to f (to e x))) (from-to e x)
  ; to-from = λ z → trans (cong (to f) (to-from e (from f z))) (to-from f z)
  }

id-left  : ∀ {A B} (e : Iso A B) x → to (transIso idIso e) x ≡ to e x
id-left e x = refl

id-right : ∀ {A B} (e : Iso A B) x → to (transIso e idIso) x ≡ to e x
id-right e x = refl

inv-right : ∀ {A B} (e : Iso A B) x → to (transIso e (symIso e)) x ≡ x
inv-right e x = from-to e x

inv-left : ∀ {A B} (e : Iso A B) y → to (transIso (symIso e) e) y ≡ y
inv-left e y = to-from e y

assoc : ∀ {A B C D} (e : Iso A B) (f : Iso B C) (g : Iso C D) x
      → to (transIso (transIso e f) g) x ≡ to (transIso e (transIso f g)) x
assoc e f g x = refl

------------------------------------------------------------------------
-- (2) Families over codes that act functorially on ≈.

record Fam : Set₁ where
  field
    F        : Code → Set
    act      : ∀ {c d} → c ≈ d → F c → F d
    act-id   : ∀ {c} (x : F c) → act {c} {c} idIso x ≡ x
    act-comp : ∀ {c d k} (e : c ≈ d) (f : d ≈ k) (x : F c)
             → act {c} {k} (transIso e f) x ≡ act {d} {k} f (act {c} {d} e x)
open Fam

-- Transport in a functorial family.
tr : (P : Fam) → ∀ {c d} → c ≈ d → F P c → F P d
tr P = act P

-- J-style elimination, endpoint-dependent motive: a value at the base
-- code gives a value at every code related to it.
J≈ : (P : Fam) {c : Code} (b : F P c) → ∀ {d} → c ≈ d → F P d
J≈ P b e = act P e b

-- Computation rule at the identity.
J≈-β : (P : Fam) {c : Code} (b : F P c) → J≈ P {c} b {c} idIso ≡ b
J≈-β P b = act-id P b

-- The families built from the codes: the code itself, a constant, products.
data Sh : Set where
  hole kU : Sh
  prod    : Sh → Sh → Sh

cong, : ∀ {A B : Set} {a a' : A} {b b' : B} → a ≡ a' → b ≡ b' → (a , b) ≡ (a' , b')
cong, refl refl = refl

⟦_⟧ : Sh → Fam
⟦ hole ⟧ = record { F = El ; act = to ; act-id = λ _ → refl ; act-comp = λ _ _ _ → refl }
⟦ kU ⟧   = record { F = λ _ → Unit ; act = λ _ u → u ; act-id = λ _ → refl ; act-comp = λ _ _ _ → refl }
⟦ prod S T ⟧ = record
  { F        = λ c → F ⟦ S ⟧ c × F ⟦ T ⟧ c
  ; act      = λ { e (a , b) → act ⟦ S ⟧ e a , act ⟦ T ⟧ e b }
  ; act-id   = λ { (a , b) → cong, (act-id ⟦ S ⟧ a) (act-id ⟦ T ⟧ b) }
  ; act-comp = λ { e f (a , b) → cong, (act-comp ⟦ S ⟧ e f a) (act-comp ⟦ T ⟧ e f b) }
  }

-- Transport along `not` in the family c ↦ c × c really moves both parts.
tr-example : tr ⟦ prod hole hole ⟧ {bool} {bool} notIso (true , false) ≡ (false , true)
tr-example = refl

------------------------------------------------------------------------
-- (3) Usage.  An element of a shape is a tree of one-variable terms, one
-- per hole.  Transport applies the forward map (a term) at each hole.

Elt : Sh → Set
Elt hole       = Tm
Elt kU         = Unit
Elt (prod S T) = Elt S × Elt T

trTm : (fwd : Tm) (S : Sh) → Elt S → Elt S
trTm fwd hole       t       = sub fwd t
trTm fwd kU         u       = u
trTm fwd (prod S T) (a , b) = trTm fwd S a , trTm fwd T b

usesIn : (S : Sh) → Elt S → Nat
usesIn hole       t       = uses t
usesIn kU         u       = 0
usesIn (prod S T) (a , b) = usesIn S a + usesIn T b

linear-leaf : ∀ fwd t → uses fwd ≡ 1 → uses (sub fwd t) ≡ uses t
linear-leaf fwd t p = trans (uses-sub fwd t) (trans (cong (_* uses t) p) (+0 (uses t)))

-- A forward map used exactly once leaves every usage count unchanged.
tr-preserves-uses : ∀ fwd → uses fwd ≡ 1 → ∀ S (x : Elt S) → usesIn S (trTm fwd S x) ≡ usesIn S x
tr-preserves-uses fwd p hole       t       = linear-leaf fwd t p
tr-preserves-uses fwd p kU         u       = refl
tr-preserves-uses fwd p (prod S T) (a , b) =
  cong₂+ (tr-preserves-uses fwd p S a) (tr-preserves-uses fwd p T b)

-- So: an element that uses the variable exactly once is still used
-- exactly once after transport, in every shape, products included.
tr-linear : ∀ fwd → uses fwd ≡ 1 → ∀ S (x : Elt S) → usesIn S x ≡ 1 → usesIn S (trTm fwd S x) ≡ 1
tr-linear fwd p S x q = trans (tr-preserves-uses fwd p S x) q

-- The hypothesis is needed: a duplicating forward map breaks it.
dup-breaks : usesIn (prod hole kU) (trTm (pair var var) (prod hole kU) (var , tt)) ≡ 2
dup-breaks = refl

------------------------------------------------------------------------
-- (4) What is NOT here (so this is not a model of full QTT):
--  * no contexts: one variable only, no per-variable multiplicity
--    annotations, no 0 / 1 / ω semiring with its ordering, no erasure;
--  * no binders: no λ, no dependent function or pair types with usage;
--  * the usage model (Tm, untyped) and the iso model (Code, El) meet only
--    through shapes Sh; there is no single typing judgement giving a term
--    both a type in `Code` and a usage count, and no proof that a
--    linear term denotes an iso's forward map;
--  * J≈ has a motive that depends on the endpoint only, not on the
--    ≈-proof; the dependent form needs equality of isos, which this
--    setting lacks without function extensionality;
--  * `Code` has no code for functions, for ≈ itself, or for a universe.
