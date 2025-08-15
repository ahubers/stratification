module Impredicative where

open import Relation.Binary.PropositionalEquality as Eq 
  renaming ([_] to [[_]]) public 

  
--------------------------------------------------------------------------------
-- kinds, kinding envs, type variables

data Kind : Set where
  ★     : Kind
  _`→_ : Kind → Kind → Kind

infixr 5 _`→_
data KEnv : Set where
  ∅ : KEnv 
  _,,_ : KEnv → Kind → KEnv

private
  variable
    Δ Δ₁ Δ₂ Δ₃ : KEnv
    κ κ₁ κ₂ : Kind
                     
data TVar : KEnv → Kind → Set where
  Z : TVar (Δ ,, κ) κ
  S : TVar Δ κ₁ → TVar (Δ ,, κ₂) κ₁

--------------------------------------------------------------------------------
-- Types

data Type (Δ : KEnv) : Kind → Set where
                                                        
  ` : 
      (α : TVar Δ κ) →
      --------
      Type Δ κ

  `λ : 
       
       (τ : Type (Δ ,, κ₁) κ₂) → 
       ---------------
       Type Δ (κ₁ `→ κ₂)

  _·_ : 
      
      (τ₁ : Type Δ (κ₁ `→ κ₂)) → 
      (τ₂ : Type Δ κ₁) → 
      ----------------
      Type Δ κ₂

  _`→_ : 

         (τ₁ : Type Δ ★) →
         (τ₂ : Type Δ ★) → 
         --------
         Type Δ ★

  `∀    :
      
          (τ : Type (Δ ,, κ) ★) →
          -------------
          Type Δ ★

--------------------------------------------------------------------------------
-- Terms

private
  variable
    τ τ₁ τ₂ τ₃ τ₄ τ₅ υ υ₁ υ₂ υ₃ υ₄ : Type Δ ★

data Env : KEnv → Set where
  ε : Env Δ
  _,,_ : Env Δ → Type Δ ★ → Env Δ

private variable
  Γ : Env Δ 

data Var : Env Δ → Type Δ κ → Set where 
  Z : Var (Γ ,, τ) τ 
  S : Var Γ υ → Var (Γ ,, τ) υ

postulate 
  weakΓ : Env Δ → Env (Δ ,, κ)
  _β[_] : ∀ (τ : Type (Δ ,, κ) ★) →  (υ : Type Δ κ) → 
            Type Δ ★

data Term : (Δ : KEnv) → Env Δ → Type Δ ★ → Set where 
  var : 

          Var Γ τ →
          -------------
          Term Δ Γ τ

  `λ : 

           (τ : Type Δ ★) → Term Δ (Γ ,, τ) υ →
           -------------------------------------
           Term Δ Γ (τ `→ υ)

  _·_ :

          Term Δ Γ (τ `→ υ) → Term Δ Γ τ →
          ----------------------------
          Term Δ Γ υ

  `Λ : ∀ {Γ : Env Δ}
         (κ : Kind) {τ : Type (Δ ,, κ) ★} →

         Term (Δ ,, κ) (weakΓ Γ) τ →
         ----------------------------------------------------
         Term Δ Γ (`∀ τ)


  _·[_] : ∀ {Γ : Env Δ}
            {κ : Kind} {τ : Type (Δ ,, κ) ★} →

            Term Δ Γ (`∀ τ) → (υ : Type Δ κ) →
            ----------------------------------
            Term Δ Γ (τ β[ υ ])

--------------------------------------------------------------------------------
-- conversion helpers

convΓ : {Δ : KEnv} {τ : Type Δ ★} {Γ Γ' : Env Δ} → 
        Γ ≡ Γ' → Term Δ Γ τ → Term Δ Γ' τ
convΓ refl M = M

conv : {Δ : KEnv} {τ τ' : Type Δ ★} {Γ : Env Δ} → 
        τ ≡ τ' → Term Δ Γ τ → Term Δ Γ τ'
conv refl M = M

