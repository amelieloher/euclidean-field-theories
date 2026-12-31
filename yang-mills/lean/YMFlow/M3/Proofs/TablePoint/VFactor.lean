module

public import YMFlow.M3.Proofs.TablePoint.Factor
public import YMFlow.Paper.Defs.AppBInt
import Mathlib.Tactic.FinCases

/-!
# x.table.point, helper: the factors `L_b` of (e.vgraph)

A family of matrix lines with the jets of Comp (`Kit`) gives, for every slot `b`, permutation `σ` and indices, the
representation of `vgraphFactor` by Comp's `vfactor`: `D^{(1)}_i` acts when `b = 0`, `D^{(2)}_{i'}` when `σ(b) = 0`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.TablePoint

open YMFlow YMFlow.M3.Table

variable {N : ℕ}

/-- A family of matrix lines `G` with coefficients `c` and the jets `Zf` of Comp. -/
structure Kit (X : Lie N) (env : ℕ → ℝ) (x : Dir → ℝ) (G : MatLine N) (c : Fin 4 → Fin 4 → ℕ → (Dir → ℝ) → ℝ)
    (Zf : Option ℕ → Option ℕ → ℕ → ℕ → ZV) : Prop where
  zp : ∀ t a a', IsZp X t (G t a a') (c a a')
  c3 : ∀ a a', ∀ y ∈ U0, c a a' 3 y = 0
  c4 : ∀ a a', ∀ y ∈ U0, c a a' 4 y = 0
  jet : ∀ (i k : Option (Fin 4)) (a a' : Fin 4) (n : ℕ),
    JetOf env x (optDir i) (optDir k) (c a a' n) (zvC (Zf (i.map Fin.val) (k.map Fin.val) a.val a'.val) n)

/-- The factor of Comp for the jets `Zf`. -/
def vsel (Zf : Option ℕ → Option ℕ → ℕ → ℕ → ZV) (b σb : Fin 3) (i j i' j' : Fin 4) : ZP :=
  if b = 0 then
    (if σb = 0 then d12 i.val i'.val (Zf (some i.val) (some i'.val) (![j, i, j] b).val (![j', i', j'] σb).val)
     else d1 i.val (Zf (some i.val) none (![j, i, j] b).val (![j', i', j'] σb).val))
  else
    (if σb = 0 then d2 i'.val (Zf none (some i'.val) (![j, i, j] b).val (![j', i', j'] σb).val)
     else val (Zf none none (![j, i, j] b).val (![j', i', j'] σb).val))

theorem vfactor_G (sN : ℕ → ℕ) (b σb : Fin 3) (hσ : sN b.val = σb.val) (i j i' j' : Fin 4) :
    vfactor sN b.val false i.val j.val i'.val j'.val = vsel (fun oi ok a a' => (lines oi ok).G a a') b σb i j i' j' := by
  unfold vfactor vsel
  rw [hσ]
  fin_cases b <;> fin_cases σb <;> rfl

theorem vfactor_Gx (sN : ℕ → ℕ) (b σb : Fin 3) (hσ : sN b.val = σb.val) (i j i' j' : Fin 4) :
    vfactor sN b.val true i.val j.val i'.val j'.val = vsel (fun oi ok a a' => (lines oi ok).Gx a a') b σb i j i' j' := by
  unfold vfactor vsel
  rw [hσ]
  fin_cases b <;> fin_cases σb <;> rfl

variable {X : Lie N} {env : ℕ → ℝ} {x : Dir → ℝ} {G : MatLine N} {c : Fin 4 → Fin 4 → ℕ → (Dir → ℝ) → ℝ}
  {Zf : Option ℕ → Option ℕ → ℕ → ℕ → ZV}

theorem kit_factor (K : Kit X env x G c Zf) (hx : x ∈ U0) (hperp : ∀ i : Fin 4, peval env (perpP i.val) = perpV x i)
    (b : Fin 3) (σ : Equiv.Perm (Fin 3)) (i j i' j' : Fin 4) :
    ZRep X env (fun t => vgraphFactor X G b σ i j i' j' t x) (vsel Zf b (σ b) i j i' j') := by
  unfold vgraphFactor vsel
  by_cases hb : b = 0
  · by_cases hs : σ b = 0
    · simp only [if_pos hb, if_pos hs]
      exact zrep_d12 hx hperp (fun t => K.zp t _ _) (K.c3 _ _) (K.c4 _ _) i i' (fun n => K.jet (some i) (some i') _ _ n)
    · simp only [if_pos hb, if_neg hs]
      exact zrep_d1 hx hperp (fun t => K.zp t _ _) (K.c4 _ _) i (fun n => K.jet (some i) none _ _ n)
  · by_cases hs : σ b = 0
    · simp only [if_neg hb, if_pos hs]
      exact zrep_d2 hx hperp (fun t => K.zp t _ _) (K.c4 _ _) i' (fun n => K.jet none (some i') _ _ n)
    · simp only [if_neg hb, if_neg hs]
      exact zrep_val hx (fun t => K.zp t _ _) (fun n => K.jet none none _ _ n)

end YMFlow.M3.Proofs.TablePoint
