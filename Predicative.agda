module Predicative where

open import Agda.Primitive 
open import Level 

open import Relation.Binary.PropositionalEquality as Eq 
  renaming ([_] to [[_]]) public 

private
  variable
    ι ι' ι₁ ι₂ ι₃ ι₄ ικ ιΔ ιΓ : Level 
  
--------------------------------------------------------------------------------
-- kinds, kinding envs, type variables

data Kind : Level → Set where
  ★     : Kind ι
  _`→_ : Kind ι₁ → Kind ι₂ → Kind (ι₁ ⊔ ι₂)

infixr 5 _`→_
  
data KEnv : Level → Set where
  ∅ : KEnv ι 
  _,,_ : KEnv ι₁ → Kind ι₂ → KEnv (ι₁ ⊔ ι₂)

private
  variable
    Δ Δ₁ Δ₂ Δ₃ : KEnv ι
    κ κ₁ κ₂ : Kind ι
                     
data TVar : KEnv ι₁ → Kind ι₂ → Set where
  Z : TVar (Δ ,, κ) κ
  S : TVar Δ κ₁ → TVar (Δ ,, κ₂) κ₁

--------------------------------------------------------------------------------
-- Types

data Type {ι₁} (Δ : KEnv ι₁) : ∀ {ι₂} → Kind ι₂ → Set where
                                                        
  ` : 
      (α : TVar Δ κ) →
      --------
      Type Δ κ

  `λ : {κ₁ : Kind ι₁} {κ₂ : Kind ι₂} → 
       
       (τ : Type (Δ ,, κ₁) κ₂) → 
       ---------------
       Type Δ (κ₁ `→ κ₂)

  _·_ : 
      
      (τ₁ : Type Δ (κ₁ `→ κ₂)) → 
      (τ₂ : Type Δ κ₁) → 
      ----------------
      Type Δ κ₂

  _`→_ : 

         (τ₁ : Type Δ (★ {ι₁})) →
         (τ₂ : Type Δ (★ {ι₂})) → 
         --------
         Type Δ (★ {ι₁ ⊔ ι₂})

  `∀    :
      
          {κ : Kind ικ} → (τ : Type (Δ ,, κ) (★ {ι})) →
          -------------
          Type Δ (★ {ι ⊔ (lsuc ικ)})

--------------------------------------------------------------------------------
-- Terms

data Env : KEnv ι → Level → Set where
  ε : Env Δ lzero
  _,,_ : Env Δ ιΔ → Type Δ (★ {ι}) → Env Δ (ιΔ ⊔ ι)

data Var : Env Δ ι → Type Δ κ → Set where 
  Z : ∀ {Γ : Env Δ ι} {τ : Type Δ (★ {ι'})} → 
        Var (Γ ,, τ) τ 
  S : ∀ {Γ : Env Δ ι} {τ : Type Δ (★ {ι₁})} {υ : Type Δ (★ {ι₂})} → 
        Var Γ υ → Var (Γ ,, τ) υ

private
  variable
    τ τ₁ τ₂ τ₃ τ₄ τ₅ : Type Δ (★ {ι})        

postulate 
  weakΓ : ∀ {κ : Kind ι} → Env Δ ιΓ → Env (Δ ,, κ) ιΓ 
  _β[_] : ∀ (τ : Type (Δ ,, κ) (★ {ι})) →  (υ : Type Δ κ) → 
            Type Δ (★ {ι})

data Term : KEnv ιΔ → Env Δ ιΓ → Type Δ (★ {ι}) → Set where 
  var : ∀ {Γ : Env Δ ιΓ} {τ : Type Δ (★ {ι})} →

          Var Γ τ →
          -------------
          Term Δ Γ τ

  `λ : ∀  {Γ : Env Δ ιΓ} {υ : Type Δ (★ {ι₁})}

           (τ : Type Δ (★ {ι₂})) → Term Δ (Γ ,, τ) υ →
           -------------------------------------
           Term Δ Γ (τ `→ υ)

  _·_ : ∀ {Γ : Env Δ ιΓ}
          {τ : Type Δ (★ {ι₁})} {υ : Type Δ (★ {ι₂})} →

          Term Δ Γ (τ `→ υ) → Term Δ Γ τ →
          ----------------------------
          Term Δ Γ υ

  `Λ : ∀ {Γ : Env Δ ιΓ}
         (κ : Kind ικ) {τ : Type (Δ ,, κ) (★ {ι})} →

         Term (Δ ,, κ) (weakΓ Γ) τ →
         ----------------------------------------------------
         Term Δ Γ (`∀ τ)


  _·[_] : ∀ {Γ : Env Δ ιΓ}
            {κ : Kind ικ} {τ : Type (Δ ,, κ) (★ {ι})} →

            Term Δ Γ (`∀ τ) → (υ : Type Δ κ) →
            ----------------------------------
            Term Δ Γ (τ β[ υ ])

--------------------------------------------------------------------------------
-- Conversion helpers

convΓ : {Δ : KEnv ιΔ} {τ : Type Δ (★ {ι})} {Γ Γ' : Env Δ ιΓ} → 
        Γ ≡ Γ' → Term Δ Γ τ → Term Δ Γ' τ
convΓ refl M = M
