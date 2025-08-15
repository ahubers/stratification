module Stratification where 

open import Predicative 
import Impredicative as I

open import Agda.Primitive 
open import Level 
open import Data.Product

open import Relation.Binary.PropositionalEquality as Eq 
  renaming ([_] to [[_]]) public d

private
  variable
    ι ι' ι₁ ι₂ ι₃ ι₄ ικ ιΔ ιΓ : Level 

--------------------------------------------------------------------------------
-- Erasure 

∣_∣k : Kind ι → I.Kind 
∣ ★ ∣k = I.★
∣ κ₁ `→ κ₂ ∣k = ∣ κ₁ ∣k I.`→ ∣ κ₂ ∣k

∣_∣ke : KEnv ιΔ → I.KEnv
∣ ∅ ∣ke = I.∅
∣ Δ ,, κ ∣ke = ∣ Δ ∣ke I.,, ∣ κ ∣k  

lookupTVar : ∀ {κ : Kind ι} → (Δ : KEnv ιΔ) → TVar Δ κ → I.TVar ∣ Δ ∣ke (∣ κ ∣k)
lookupTVar Δ Z = I.Z
lookupTVar (Δ ,, κ) (S v) = I.S (lookupTVar Δ v)


∣_∣t : ∀ {κ : Kind ικ}
        {Δ : KEnv ιΔ} → 
        Type Δ κ → I.Type (∣ Δ ∣ke) (∣ κ ∣k)
∣_∣t {Δ = Δ} (` α) = I.` (lookupTVar Δ α)
∣ `λ τ ∣t = I.`λ ∣ τ ∣t 
∣ τ · υ ∣t = ∣ τ ∣t I.· ∣ υ ∣t
∣ τ `→ υ ∣t = ∣ τ ∣t I.`→ ∣ υ ∣t 
∣ `∀ τ ∣t = I.`∀ ∣ τ ∣t 

∣_∣e : ∀ {Δ : KEnv ιΔ} → 
        Env Δ ιΓ → 
        I.Env ∣ Δ ∣ke
∣ ε ∣e = I.ε
∣ Γ ,, x ∣e = ∣ Γ ∣e  I.,, ∣ x ∣t 


lookup : ∀ {Δ : KEnv ιΔ} {τ : Type Δ (★ {ι})} → 
           (Γ : Env Δ ιΓ) → Var Γ τ → I.Var (∣ Γ ∣e) (∣ τ ∣t)
lookup _ Z = I.Z
lookup (Γ ,, _) (S v) = I.S (lookup Γ v)

postulate
  ↻-weaken-erase : ∀ {Δ : KEnv ιΔ} {κ : Kind ι} (Γ : Env Δ ιΓ) → 
              (I.weakΓ ∣ Γ ∣e) ≡ ∣ weakΓ {κ = κ} Γ ∣e 
  ↻-β-erase : ∀ {Δ : KEnv ιΔ} {κ : Kind ικ} → 
                (τ : Type (Δ ,, κ) (★ {ι})) → (υ : Type Δ κ) → 
                ∣ τ ∣t I.β[ ∣ υ ∣t ] ≡ ∣ τ β[ υ ] ∣t 

∣_∣ : ∀ {Δ : KEnv ιΔ} {Γ : Env Δ ιΓ} {τ : Type Δ (★ {ι})} → 
        Term Δ Γ τ → 
        I.Term (∣ Δ ∣ke) (∣ Γ ∣e) (∣ τ ∣t)
∣_∣ {Γ = Γ} (var x) = I.var (lookup Γ x)
∣ `λ τ M ∣ = I.`λ ∣ τ ∣t ∣ M ∣
∣ M · N ∣ = ∣ M ∣ I.· ∣ N ∣
∣_∣ {Γ = Γ} (`Λ κ M) = I.`Λ ∣ κ ∣k (I.convΓ (sym (↻-weaken-erase Γ)) ∣ M ∣)
∣ M ·[ υ ] ∣ = I.conv (↻-β-erase _ υ) (∣ M ∣ I.·[ ∣ υ ∣t ])

--------------------------------------------------------------------------------
-- Stratification
               
stratify : ∀ {Δ : KEnv ιΔ} {Γ : Env Δ ιΓ} {τ : Type Δ (★ {ι})} → 
             (M : I.Term (∣ Δ ∣ke) (∣ Γ ∣e)  (∣ τ ∣t)) → 
             Σ[ N ∈ Term Δ Γ τ ]
              ∣ N ∣ ≡ M 
stratify M = {!!}  
