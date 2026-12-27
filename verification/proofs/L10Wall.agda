-- SPDX-License-Identifier: CC-BY-SA-4.0
--
-- The L10 wall (QTT cannot express univalence), checked parts.
-- Check:  agda verification/proofs/L10Wall.agda     (Agda 2.8 / 2.9, no library)
-- Nothing is assumed: UIP and univalence appear only as explicit arguments.
{-# OPTIONS --safe --without-K #-}
module L10Wall where

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _*_)

infix 4 _≡_
data _≡_ {a} {A : Set a} (x : A) : A → Set a where
  refl : x ≡ x

data Bool : Set where
  true false : Bool

data ⊥ : Set where

sym : ∀ {a} {A : Set a} {x y : A} → x ≡ y → y ≡ x
sym refl = refl

trans : ∀ {a} {A : Set a} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
trans refl q = q

cong : ∀ {a b} {A : Set a} {B : Set b} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
cong f refl = refl

transport : {A B : Set} → A ≡ B → A → B
transport refl x = x

record Iso (A B : Set) : Set where
  field
    to      : A → B
    from    : B → A
    from-to : ∀ x → from (to x) ≡ x
    to-from : ∀ y → to (from y) ≡ y
open Iso

not : Bool → Bool
not true  = false
not false = true

not-not : ∀ b → not (not b) ≡ b
not-not true  = refl
not-not false = refl

notIso : Iso Bool Bool
notIso = record { to = not ; from = not ; from-to = not-not ; to-from = not-not }

true≢false : true ≡ false → ⊥
true≢false p = transport (cong T p) tt
  where
  data ⊤ : Set where tt : ⊤
  T : Bool → Set
  T true  = ⊤
  T false = ⊥

------------------------------------------------------------------------
-- Part 1.  UIP + univalence at Bool is contradictory.
--
-- Hypotheses, both explicit:
--   uip  : any two proofs of Bool ≡ Bool are equal
--          (an instance of what Idris 2's equality matching gives);
--   ua   : every isomorphism Bool ≅ Bool gives a proof of Bool ≡ Bool;
--   ua-β : transport along that proof computes as the map.
-- ua/ua-β are consequences of full univalence, so this is the stronger
-- form of the theorem (weaker hypotheses).

wall : (uip  : (p q : Bool ≡ Bool) → p ≡ q)
       (ua   : Iso Bool Bool → Bool ≡ Bool)
       (ua-β : ∀ e x → transport (ua e) x ≡ to e x)
     → ⊥
wall uip ua ua-β =
  true≢false (trans (sym (cong (λ p → transport p true) (uip (ua notIso) refl)))
                    (ua-β notIso true))

------------------------------------------------------------------------
-- Part 2.  What survives (this closed universe only; ua≈ is true by
-- definition of ≈, the content is ≈-not-unique): equivalence kept as its own relation on a
-- closed set of codes, with transport along it.  Built, not assumed.

data Code : Set where
  bool unit : Code
  _⊗_ : Code → Code → Code

data Unit : Set where tt : Unit

record _×_ (A B : Set) : Set where
  constructor _,_
  field fst : A ; snd : B

El : Code → Set
El bool    = Bool
El unit    = Unit
El (c ⊗ d) = El c × El d

-- "Equality" of codes is isomorphism of their meanings.
_≈_ : Code → Code → Set
c ≈ d = Iso (El c) (El d)

coe : ∀ {c d} → c ≈ d → El c → El d
coe e = to e

-- Univalence for ≈ : every iso is a ≈-proof and transport computes.
ua≈ : ∀ {c d} → Iso (El c) (El d) → c ≈ d
ua≈ e = e

ua≈-β : ∀ {c d} (e : Iso (El c) (El d)) x → coe (ua≈ {c} {d} e) x ≡ to e x
ua≈-β e x = refl

idIso : ∀ {A} → Iso A A
idIso = record { to = λ x → x ; from = λ x → x ; from-to = λ _ → refl ; to-from = λ _ → refl }

-- The price: ≈ is not proof-irrelevant.  Two ≈-proofs of bool ≈ bool differ.
≈-not-unique : ((p q : bool ≈ bool) → p ≡ q) → ⊥
≈-not-unique h = true≢false (cong (λ e → to e true) (h idIso notIso))

------------------------------------------------------------------------
-- Part 3.  Usage counts.  A map in one variable is a term; `uses`
-- counts occurrences of the variable.  Composition multiplies counts,
-- so transport along an equivalence (= applying its forward map) is
-- linear exactly when that map is.

data Tm : Set where
  var  : Tm
  unit : Tm
  pair : Tm → Tm → Tm

uses : Tm → Nat
uses var        = 1
uses unit       = 0
uses (pair s t) = uses s + uses t

-- sub f g : the map f after the map g
sub : Tm → Tm → Tm
sub var        g = g
sub unit       g = unit
sub (pair s t) g = pair (sub s g) (sub t g)

+0 : ∀ n → n + 0 ≡ n
+0 zero    = refl
+0 (suc n) = cong suc (+0 n)

+-assoc : ∀ a b c → (a + b) + c ≡ a + (b + c)
+-assoc zero    b c = refl
+-assoc (suc a) b c = cong suc (+-assoc a b c)

distrib : ∀ a b c → (a + b) * c ≡ a * c + b * c
distrib zero    b c = refl
distrib (suc a) b c = trans (cong (c +_) (distrib a b c)) (sym (+-assoc c (a * c) (b * c)))

cong₂+ : ∀ {a a' b b'} → a ≡ a' → b ≡ b' → a + b ≡ a' + b'
cong₂+ refl refl = refl

uses-sub : ∀ f g → uses (sub f g) ≡ uses f * uses g
uses-sub var        g = sym (+0 (uses g))
uses-sub unit       g = refl
uses-sub (pair s t) g =
  trans (cong₂+ (uses-sub s g) (uses-sub t g)) (sym (distrib (uses s) (uses t) (uses g)))

-- Transport along an equivalence whose forward map is the term `fwd`,
-- applied to an argument built by `arg`.
transport-linear : ∀ fwd arg → uses fwd ≡ 1 → uses arg ≡ 1 → uses (sub fwd arg) ≡ 1
transport-linear fwd arg p q = trans (uses-sub fwd arg) (cong₂* p q)
  where
  cong₂* : ∀ {a a' b b'} → a ≡ a' → b ≡ b' → a * b ≡ a' * b'
  cong₂* refl refl = refl

-- A non-linear forward map makes transport non-linear: the diagonal uses
-- its argument twice, an erasing map uses it zero times.
dup-uses-twice : uses (sub (pair var var) var) ≡ 2
dup-uses-twice = refl

erase-uses-zero : uses (sub unit var) ≡ 0
erase-uses-zero = refl
