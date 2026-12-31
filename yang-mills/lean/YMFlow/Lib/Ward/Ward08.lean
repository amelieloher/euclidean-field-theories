module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Analysis.PSeries
public import YMFlow.M3.Statements.Common
public import YMFlow.Lib.Graphs.Graphs01
public import YMFlow.Lib.Majorant.Majorant02
public import YMFlow.Lib.Misc.Misc06
public import YMFlow.Lib.SUChart.SUChart04
public import YMFlow.Lib.SUChart.SUChart05
public import YMFlow.Lib.Taylor.Taylor06
public import YMFlow.Lib.Taylor.Taylor08
public import YMFlow.Lib.Taylor.Taylor17
public import YMFlow.Lib.Taylor.Taylor21
public import YMFlow.Lib.Taylor.Taylor22
public import YMFlow.Lib.Taylor.Taylor25
public import YMFlow.Lib.Taylor.Taylor33
public import YMFlow.Lib.Ward.Ward02
public import YMFlow.Lib.Ward.Ward03
public import YMFlow.Lib.Ward.Ward04
public import YMFlow.Lib.Ward.Ward05
public import YMFlow.Lib.Ward.Ward07

/-!
# YMFlow.Lib.Ward.Ward08

Library subject `Ward`: canonical copies of declarations that two or more proofs of M1, M2, M3 had copied,
moved here unchanged except for their names. Sources:

- `YMFlow.M3.Proofs.Ward.GD`
- `YMFlow.M3.Proofs.Ward.LS`
- `YMFlow.M3.Proofs.Ward.TSum`
- `YMFlow.M3.Proofs.Ward.TK`
- `YMFlow.M3.Proofs.Ward.TK2`
- `YMFlow.M3.Proofs.Ward.WtS`
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Ward

open scoped Matrix.Norms.Frobenius Topology ContDiff
open Filter
open YMFlow
variable {N : ℕ} {Ix : Type} [DecidableEq Ix]
variable (v : Ix → GLab N → ℝ → Lie N → Lie N) (h : Ix → ℝ → Lie N → ℝ)
variable {v h} {supp : Pt ℤ → Finset Ix}

/-- A sum over the labels at a point which sees only the link `k`. -/
theorem sum_link {s : Finset Ix} {k : Ix} {y : Lie N} (hk : k ∉ s → y = 0) (L : Lie N →L[ℝ] ℝ) {F : Ix × LieIdx N → ℝ}
    (hF : ∀ j, F j = if j.1 = k then inner ℝ (lieBasis N j.2) y * L (lieBasis N j.2) else 0) :
    ∑ j ∈ s ×ˢ (Finset.univ : Finset (LieIdx N)), F j = L y := by
  have e : L y = ∑ γ, inner ℝ (lieBasis N γ) y * L (lieBasis N γ) := by
    conv_lhs => rw [YMFlow.Lib.SUChart.lie_eq_sum y, map_sum]
    exact Finset.sum_congr rfl fun γ _ => by rw [map_smul, smul_eq_mul]
  rw [Finset.sum_product]
  by_cases hs : k ∈ s
  · rw [Finset.sum_eq_single k]
    · rw [e]; exact Finset.sum_congr rfl fun γ _ => by rw [hF]; exact if_pos rfl
    · intro j _ hj; exact Finset.sum_eq_zero fun γ _ => by rw [hF]; exact if_neg hj
    · exact fun h => absurd hs h
  · rw [hk hs, map_zero]
    refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun γ _ => ?_
    rw [hF, hk hs]; simp

end YMFlow.Lib.Ward

namespace YMFlow.Lib.Ward.GaugeV

open scoped Matrix.Norms.Frobenius Topology ContDiff
open Filter
open YMFlow
variable {N : ℕ} {Ix : Type} [DecidableEq Ix]
variable (v : Ix → GLab N → ℝ → Lie N → Lie N) (h : Ix → ℝ → Lie N → ℝ)
variable {v h} {supp : Pt ℤ → Finset Ix}

omit [DecidableEq Ix] in
theorem zero_off (g : GaugeV supp v h) (k : Ix) (φ : GLab N) (t : ℝ) (hk : k ∉ supp φ.1) : v k φ t 0 = 0 := by
  rw [g.off k φ t hk]

/-- The contraction of `𝒟φ` with `𝒟_jψ`. -/
theorem con1 (g : GaugeV supp v h) (φ ψ : GLab N) (k : Ix × LieIdx N) (t : ℝ) :
    ∑ j ∈ supp φ.1 ×ˢ (Finset.univ : Finset (LieIdx N)), vD0 v j φ t * vD1 v j k ψ t =
      inner ℝ (lieBasis N k.2) (fderiv ℝ (v k.1 ψ t) 0 (v k.1 φ t 0)) := by
  refine sum_link (L := (innerSL ℝ (lieBasis N k.2)).comp (fderiv ℝ (v k.1 ψ t) 0)) (g.zero_off k.1 φ t) fun j => ?_
  unfold vD0 vD1
  by_cases e : j.1 = k.1
  · rw [if_pos e, if_pos e, e]; rfl
  · rw [if_neg e, if_neg e, mul_zero]

theorem con2 (g : GaugeV supp v h) (φ ψ : GLab N) (i k : Ix × LieIdx N) (t : ℝ) :
    ∑ j ∈ supp φ.1 ×ˢ (Finset.univ : Finset (LieIdx N)), vD0 v j φ t * vD2 v i j k ψ t =
      if i.1 = k.1 then inner ℝ (lieBasis N k.2) (fderiv ℝ (fderiv ℝ (v k.1 ψ t)) 0 (lieBasis N i.2) (v k.1 φ t 0)) else 0 := by
  by_cases ei : i.1 = k.1
  · rw [if_pos ei]
    refine sum_link (L := (innerSL ℝ (lieBasis N k.2)).comp (fderiv ℝ (fderiv ℝ (v k.1 ψ t)) 0 (lieBasis N i.2)))
      (g.zero_off k.1 φ t) fun j => ?_
    unfold vD0 vD2
    by_cases e : j.1 = k.1
    · rw [if_pos ⟨ei, e⟩, if_pos e, e]; rfl
    · rw [if_neg fun h => e h.2, if_neg e, mul_zero]
  · rw [if_neg ei]
    refine Finset.sum_eq_zero fun j _ => ?_
    unfold vD2; rw [if_neg fun h => ei h.1, mul_zero]

theorem con3 (g : GaugeV supp v h) (φ ψ : GLab N) (i k : Ix × LieIdx N) (t : ℝ) :
    ∑ j ∈ supp φ.1 ×ˢ (Finset.univ : Finset (LieIdx N)), vD1 v i j φ t * vD1 v j k ψ t =
      if i.1 = k.1 then inner ℝ (lieBasis N k.2) (fderiv ℝ (v k.1 ψ t) 0 (fderiv ℝ (v k.1 φ t) 0 (lieBasis N i.2))) else 0 := by
  by_cases ei : i.1 = k.1
  · rw [if_pos ei]
    refine sum_link (k := k.1) (L := (innerSL ℝ (lieBasis N k.2)).comp (fderiv ℝ (v k.1 ψ t) 0)) (fun hk => ?_) fun j => ?_
    · rw [g.off k.1 φ t hk]; simp
    · unfold vD1
      by_cases e : j.1 = k.1
      · rw [if_pos e, if_pos e, if_pos (ei.trans e.symm), e]; rfl
      · rw [if_neg e, if_neg e, mul_zero]
  · rw [if_neg ei]
    refine Finset.sum_eq_zero fun j _ => ?_
    unfold vD1
    by_cases e : j.1 = k.1
    · rw [if_neg fun h => ei (h.trans e), zero_mul]
    · rw [if_neg e, mul_zero]

/-- **The commutator at `A = 0`.** -/
theorem c0 (g : GaugeV supp v h) (φ ψ : GLab N) (k : Ix × LieIdx N) (t : ℝ) :
    ∑ j ∈ supp φ.1 ×ˢ (Finset.univ : Finset (LieIdx N)), vD0 v j φ t * vD1 v j k ψ t =
      ∑ j ∈ supp ψ.1 ×ˢ (Finset.univ : Finset (LieIdx N)), vD0 v j ψ t * vD1 v j k φ t +
        ∑ c, vD0 v k (φ.1, c) t * sC φ c ψ := by
  rw [g.con1, g.con1, ← sub_eq_iff_eq_add', ← inner_sub_right, (g.comm k.1 φ ψ t).self_of_nhds, inner_sum]
  exact Finset.sum_congr rfl fun c _ => by rw [inner_smul_right, mul_comm]; rfl

/-- **The first derivative of the commutator at `A = 0`.** -/
theorem c1 (g : GaugeV supp v h) (φ ψ : GLab N) (i k : Ix × LieIdx N) (t : ℝ) :
    ∑ j ∈ supp φ.1 ×ˢ (Finset.univ : Finset (LieIdx N)), (vD1 v i j φ t * vD1 v j k ψ t + vD0 v j φ t * vD2 v i j k ψ t) =
      ∑ j ∈ supp ψ.1 ×ˢ (Finset.univ : Finset (LieIdx N)),
          (vD1 v i j ψ t * vD1 v j k φ t + vD0 v j ψ t * vD2 v i j k φ t) +
        ∑ c, vD1 v i k (φ.1, c) t * sC φ c ψ := by
  simp only [Finset.sum_add_distrib]
  rw [g.con3, g.con3, g.con2, g.con2]
  unfold vD1
  by_cases ei : i.1 = k.1
  · simp only [if_pos ei]
    have a1 := (g.ddf k.1 ψ t).clm_apply (g.df k.1 φ t).self_of_nhds
    have a2 := (g.ddf k.1 φ t).clm_apply (g.df k.1 ψ t).self_of_nhds
    have a3 := HasFDerivAt.fun_sum (u := Finset.univ) fun c (_ : c ∈ Finset.univ) =>
      (g.df k.1 (φ.1, c) t).self_of_nhds.const_smul (sC φ c ψ)
    have a4 := (a1.sub a2).unique (a3.congr_of_eventuallyEq (g.comm k.1 φ ψ t))
    have a5 := congrArg (fun L => inner ℝ (lieBasis N k.2) (L (lieBasis N i.2))) a4
    simp only [sub_apply, add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply, sum_apply, smul_apply, inner_sub_right,
      inner_add_right, inner_sum, inner_smul_right] at a5
    have a6 : ∑ c, inner ℝ (lieBasis N k.2) (fderiv ℝ (v k.1 (φ.1, c) t) 0 (lieBasis N i.2)) * sC φ c ψ =
        ∑ c, sC φ c ψ * inner ℝ (lieBasis N k.2) (fderiv ℝ (v k.1 (φ.1, c) t) 0 (lieBasis N i.2)) :=
      Finset.sum_congr rfl fun c _ => mul_comm _ _
    rw [a6]
    linarith
  · simp [if_neg ei]

end YMFlow.Lib.Ward.GaugeV

namespace YMFlow.Lib.Ward.T3

theorem add_ap (a b : T3) (n : Fin 3) : (a + b) n = a n + b n := rfl

theorem sub_ap (a b : T3) (n : Fin 3) : (a - b) n = a n - b n := rfl

theorem smul_ap (r : ℝ) (a : T3) (n : Fin 3) : (r • a) n = r * a n := rfl

end YMFlow.Lib.Ward.T3

namespace YMFlow.Lib.Ward

variable {F Gp C CG : Type} {S : LoopSpace F Gp C CG} {wF : F → ℝ} {wG : Gp → ℝ} {supp : Gp → Finset F}
  {CC : Gp → Gp → Gp → T3} {G : Fin 3 → F → F → ℝ} {Nk : Fin 3 → Gp → F → ℝ}

/-- Absolute convergence at each order from that of a family in `T3`. -/
theorem abs_of_sm {ι : Type} {f : ι → T3} {g : ι → ℝ} {n : Fin 3} (h : Sm f) (e : ∀ i, g i = f i n) :
    Summable fun i => |g i| := (h.abs n).congr fun i => by rw [e]

theorem tsum_of_sm {ι : Type} {f : ι → T3} {g : ι → ℝ} {n : Fin 3} (h : Sm f) (e : ∀ i, g i = f i n) :
    ∑' i, g i = (∑' i, f i) n := by rw [← h.coef n]; exact tsum_congr e

theorem tadG_sm (h : (VD.ofS S wF wG supp CC).Ok) (hG : GG wF wF (tl G)) (i : F) :
    Sm fun p : F × F => tl G p.1 p.2 * (VD.ofS S wF wG supp CC).S i p.2 p.1 := sm_tr h.hF h.hF hG (h.S_dd i)

theorem tadN_sm (h : (VD.ofS S wF wG supp CC).Ok) (hN : GG wG wF (tl Nk)) (i : F) :
    Sm fun p : Gp × F => tl Nk p.1 p.2 * (VD.ofS S wF wG supp CC).D1 i p.2 p.1 := sm_tr h.hG h.hF hN (h.E_dd i)

theorem tadpole_eq (h : (VD.ofS S wF wG supp CC).Ok) (hG : GG wF wF (tl G)) (hN : GG wG wF (tl Nk)) (i : F)
    (n : Fin 3) : S.tadpole G Nk i n = (VD.ofS S wF wG supp CC).P (tl G) (tl Nk) i n := by
  have t1 : ∑' p : F × F, coefProd ![fun m => G m p.1 p.2, S.phiV 3 ![i, p.2, p.1]] n =
      (L (tl G) ((VD.ofS S wF wG supp CC).S i)) n := by
    rw [L_eq h.hF h.hF hG (h.S_dd i)]
    exact tsum_of_sm (tadG_sm h hG i) fun p => T3.coefProd_two _ _ n
  have t2 : ∑' p : Gp × F, coefProd ![fun m => Nk m p.1 p.2, S.dV 1 ![i] p.2 p.1] n =
      (L (tl Nk) ((VD.ofS S wF wG supp CC).D1 i)) n := by
    rw [L_eq h.hG h.hF hN (h.E_dd i)]
    exact tsum_of_sm (tadN_sm h hN i) fun p => T3.coefProd_two _ _ n
  unfold LoopSpace.tadpole
  rw [t1, t2]
  rfl

theorem tadpole_mk (h : (VD.ofS S wF wG supp CC).Ok) (hG : GG wF wF (tl G)) (hN : GG wG wF (tl Nk)) (i : F) :
    T3.mk (fun m => S.tadpole G Nk i m) = (VD.ofS S wF wG supp CC).P (tl G) (tl Nk) i :=
  T3.ext fun n => tadpole_eq h hG hN i n

/-- `F⁴` as functions. -/
def fin4E (F : Type) : (Fin 4 → F) ≃ F × F × F × F where
  toFun p := (p 0, p 1, p 2, p 3)
  invFun q := ![q.1, q.2.1, q.2.2.1, q.2.2.2]
  left_inv p := by funext i; fin_cases i <;> rfl
  right_inv _ := rfl

theorem V_sm (h : (VD.ofS S wF wG supp CC).Ok) (hG : GG wF wF (tl G)) (i j : F) :
    Sm fun p : F × F => (VD.ofS S wF wG supp CC).V4 i j p.1 p.2 * tl G p.1 p.2 := by
  have := sm_tr h.hF h.hF hG (h.V_dd i j)
  refine (congrArg Sm (funext fun p : F × F => ?_)).mp this
  rw [mul_comm, h.V_symm i j]

theorem SGSG_sm (h : (VD.ofS S wF wG supp CC).Ok) (hG : GG wF wF (tl G)) (i j : F) :
    Sm fun p : Fin 4 → F => tl G (p 0) (p 1) * (VD.ofS S wF wG supp CC).S i (p 1) (p 2) * tl G (p 2) (p 3) *
      (VD.ofS S wF wG supp CC).S j (p 3) (p 0) :=
  Sm.comp_inj (f := fun q : F × F × F × F => tl G q.1 q.2.1 * (VD.ofS S wF wG supp CC).S i q.2.1 q.2.2.1 *
    tl G q.2.2.1 q.2.2.2 * (VD.ofS S wF wG supp CC).S j q.2.2.2 q.1) (g := fin4E F)
    (sm_four h.hF h.hF h.hF h.hF hG (h.S_dd i) hG (h.S_dd j)) (fin4E F).injective

theorem E2_sm (h : (VD.ofS S wF wG supp CC).Ok) (hN : GG wG wF (tl Nk)) (i j : F) :
    Sm fun p : Gp × F => tl Nk p.1 p.2 * (VD.ofS S wF wG supp CC).D2 i j p.2 p.1 :=
  sm_tr h.hG h.hF hN (h.E2_dd i j)

theorem NENE_sm (h : (VD.ofS S wF wG supp CC).Ok) (hN : GG wG wF (tl Nk)) (i j : F) :
    Sm fun p : Gp × F × Gp × F => tl Nk p.1 p.2.1 * (VD.ofS S wF wG supp CC).D1 i p.2.1 p.2.2.1 *
      tl Nk p.2.2.1 p.2.2.2 * (VD.ofS S wF wG supp CC).D1 j p.2.2.2 p.1 :=
  sm_four h.hG h.hF h.hG h.hF hN (h.E_dd i) hN (h.E_dd j)

theorem cutSigma_eq (h : (VD.ofS S wF wG supp CC).Ok) (hG : GG wF wF (tl G)) (hN : GG wG wF (tl Nk)) (i j : F)
    (n : Fin 3) : S.cutSigma G Nk i j n = (VD.ofS S wF wG supp CC).Sig (tl G) (tl Nk) i j n := by
  have e1 : ∑' p : F × F, (VD.ofS S wF wG supp CC).V4 i j p.1 p.2 * tl G p.1 p.2 =
      L (tl G) ((VD.ofS S wF wG supp CC).V4 i j) := by
    rw [L_eq h.hF h.hF hG (h.V_dd i j)]
    exact tsum_congr fun p => by rw [mul_comm, h.V_symm i j]
  have e2 : ∑' p : Fin 4 → F, tl G (p 0) (p 1) * (VD.ofS S wF wG supp CC).S i (p 1) (p 2) * tl G (p 2) (p 3) *
      (VD.ofS S wF wG supp CC).S j (p 3) (p 0) =
      L (tl G) (mm ((VD.ofS S wF wG supp CC).S i) (mm (tl G) ((VD.ofS S wF wG supp CC).S j))) := by
    rw [← tsum_four h.hF h.hF h.hF h.hF hG (h.S_dd i) hG (h.S_dd j)]
    exact (fin4E F).tsum_eq fun q => tl G q.1 q.2.1 * (VD.ofS S wF wG supp CC).S i q.2.1 q.2.2.1 *
      tl G q.2.2.1 q.2.2.2 * (VD.ofS S wF wG supp CC).S j q.2.2.2 q.1
  have t1 : ∑' p : F × F, coefProd ![S.phiV 4 ![i, j, p.1, p.2], fun m => G m p.1 p.2] n =
      (L (tl G) ((VD.ofS S wF wG supp CC).V4 i j)) n := by
    rw [← e1]; exact tsum_of_sm (V_sm h hG i j) fun p => T3.coefProd_two _ _ n
  have t2 : ∑' p : Fin 4 → F, coefProd ![fun m => G m (p 0) (p 1), S.phiV 3 ![i, p 1, p 2],
      fun m => G m (p 2) (p 3), S.phiV 3 ![j, p 3, p 0]] n =
      (L (tl G) (mm ((VD.ofS S wF wG supp CC).S i) (mm (tl G) ((VD.ofS S wF wG supp CC).S j)))) n := by
    rw [← e2]; exact tsum_of_sm (SGSG_sm h hG i j) fun p => T3.coefProd_four _ _ _ _ n
  have t3 : ∑' p : Gp × F, coefProd ![fun m => Nk m p.1 p.2, S.dV 2 ![i, j] p.2 p.1] n =
      (L (tl Nk) ((VD.ofS S wF wG supp CC).D2 i j)) n := by
    rw [L_eq h.hG h.hF hN (h.E2_dd i j)]; exact tsum_of_sm (E2_sm h hN i j) fun p => T3.coefProd_two _ _ n
  have t4 : ∑' p : Gp × F × Gp × F, coefProd ![fun m => Nk m p.1 p.2.1, S.dV 1 ![i] p.2.1 p.2.2.1,
      fun m => Nk m p.2.2.1 p.2.2.2, S.dV 1 ![j] p.2.2.2 p.1] n =
      (L (tl Nk) (mm ((VD.ofS S wF wG supp CC).D1 i) (mm (tl Nk) ((VD.ofS S wF wG supp CC).D1 j)))) n := by
    rw [← tsum_four h.hG h.hF h.hG h.hF hN (h.E_dd i) hN (h.E_dd j)]
    exact tsum_of_sm (NENE_sm h hN i j) fun p => T3.coefProd_four _ _ _ _ n
  unfold LoopSpace.cutSigma
  rw [t1, t2, t3, t4]
  rfl

theorem cutSigma_mk (h : (VD.ofS S wF wG supp CC).Ok) (hG : GG wF wF (tl G)) (hN : GG wG wF (tl Nk)) (i j : F) :
    T3.mk (fun m => S.cutSigma G Nk i j m) = (VD.ofS S wF wG supp CC).Sig (tl G) (tl Nk) i j :=
  T3.ext fun n => cutSigma_eq h hG hN i j n

/-- The regrouping of the labels of the first sum of `𝒴`. -/
def yE (F Gp : Type) : (F × F) × (Gp × F) ≃ F × F × Gp × F where
  toFun p := (p.1.2, p.1.1, p.2.1, p.2.2)
  invFun q := ((q.2.1, q.1), (q.2.2.1, q.2.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

theorem Y1_sm (h : (VD.ofS S wF wG supp CC).Ok) (hG : GG wF wF (tl G)) (hGs : ∀ i j, tl G i j = tl G j i)
    (hN : GG wG wF (tl Nk)) (k : F) (φ : Gp) :
    Sm fun pq : (F × F) × (Gp × F) => (VD.ofS S wF wG supp CC).D1 pq.1.1 k pq.2.1 * tl Nk pq.2.1 pq.2.2 *
      (VD.ofS S wF wG supp CC).D1 pq.1.2 pq.2.2 φ * tl G pq.1.1 pq.1.2 := by
  have := (sm_four h.hF h.hF h.hG h.hF hG (h.H_dd k) hN (h.B_dd φ)).comp_inj (yE F Gp).injective
  refine (congrArg Sm (funext fun p => ?_)).mp this
  show tl G p.1.2 p.1.1 * (VD.ofS S wF wG supp CC).D1 p.1.1 k p.2.1 * tl Nk p.2.1 p.2.2 *
    (VD.ofS S wF wG supp CC).D1 p.1.2 p.2.2 φ = _
  rw [hGs p.1.2 p.1.1]; ring

theorem Y2_sm (h : (VD.ofS S wF wG supp CC).Ok) (hG : GG wF wF (tl G)) (hGs : ∀ i j, tl G i j = tl G j i) (k : F)
    (φ : Gp) : Sm fun p : F × F => (VD.ofS S wF wG supp CC).D2 p.1 p.2 k φ * tl G p.1 p.2 := by
  have := (sm_tr h.hF h.hF hG (h.DD2_dd k φ)).swap
  refine (congrArg Sm (funext fun p => ?_)).mp this
  show tl G p.2 p.1 * (VD.ofS S wF wG supp CC).D2 p.1 p.2 k φ = _
  rw [hGs p.2 p.1, mul_comm]

theorem cutY_eq (h : (VD.ofS S wF wG supp CC).Ok) (hG : GG wF wF (tl G)) (hGs : ∀ i j, tl G i j = tl G j i)
    (hN : GG wG wF (tl Nk)) (k : F) (φ : Gp) (n : Fin 3) :
    S.cutY G Nk k φ n = (VD.ofS S wF wG supp CC).Y (tl G) (tl Nk) k φ n := by
  have s1 := Y1_sm h hG hGs hN k φ
  have s2 := Y2_sm h hG hGs k φ
  have e1 : ∑' pq : (F × F) × (Gp × F), (VD.ofS S wF wG supp CC).D1 pq.1.1 k pq.2.1 * tl Nk pq.2.1 pq.2.2 *
      (VD.ofS S wF wG supp CC).D1 pq.1.2 pq.2.2 φ * tl G pq.1.1 pq.1.2 =
      L (tl G) (mm ((VD.ofS S wF wG supp CC).H k) (mm (tl Nk) ((VD.ofS S wF wG supp CC).B φ))) := by
    rw [← tsum_four h.hF h.hF h.hG h.hF hG (h.H_dd k) hN (h.B_dd φ)]
    refine Eq.trans (tsum_congr fun p => ?_) ((yE F Gp).tsum_eq fun q : F × F × Gp × F => tl G q.1 q.2.1 *
      (VD.ofS S wF wG supp CC).H k q.2.1 q.2.2.1 * tl Nk q.2.2.1 q.2.2.2 *
      (VD.ofS S wF wG supp CC).B φ q.2.2.2 q.1)
    show _ = tl G p.1.2 p.1.1 * (VD.ofS S wF wG supp CC).D1 p.1.1 k p.2.1 * tl Nk p.2.1 p.2.2 *
      (VD.ofS S wF wG supp CC).D1 p.1.2 p.2.2 φ
    rw [hGs p.1.2 p.1.1]; ring
  have e2 : ∑' p : F × F, (VD.ofS S wF wG supp CC).D2 p.1 p.2 k φ * tl G p.1 p.2 =
      L (tl G) ((VD.ofS S wF wG supp CC).DD2 k φ) := by
    rw [L_eq h.hF h.hF hG (h.DD2_dd k φ)]
    refine Eq.trans (tsum_congr fun p => ?_) ((Equiv.prodComm F F).tsum_eq fun p : F × F => tl G p.1 p.2 *
      (VD.ofS S wF wG supp CC).DD2 k φ p.2 p.1)
    show _ = tl G p.2 p.1 * (VD.ofS S wF wG supp CC).D2 p.1 p.2 k φ
    rw [hGs p.2 p.1, mul_comm]
  have t1 : ∀ p : F × F, ∑' q : Gp × F, coefProd ![S.dV 1 ![p.1] k q.1, fun m => Nk m q.1 q.2, S.dV 1 ![p.2] q.2 φ,
      fun m => G m p.1 p.2] n = (∑' q : Gp × F, (VD.ofS S wF wG supp CC).D1 p.1 k q.1 * tl Nk q.1 q.2 *
        (VD.ofS S wF wG supp CC).D1 p.2 q.2 φ * tl G p.1 p.2) n := fun p =>
    tsum_of_sm (s1.fst p) fun q => T3.coefProd_four _ _ _ _ n
  have t2 : ∀ p : F × F, coefProd ![S.dV 2 ![p.1, p.2] k φ, fun m => G m p.1 p.2] n =
      ((VD.ofS S wF wG supp CC).D2 p.1 p.2 k φ * tl G p.1 p.2) n := fun p => T3.coefProd_two _ _ n
  unfold LoopSpace.cutY
  simp only [t1, t2]
  have r1 := (s1.iter.abs n).of_abs
  have r2 := ((s2.abs n).of_abs).mul_left (1 / 2)
  rw [Summable.tsum_sub r1 r2, tsum_mul_left, s1.iter.coef n, s2.coef n, ← s1.tsum_prod, e1, e2]
  rfl

theorem cutY_mk (h : (VD.ofS S wF wG supp CC).Ok) (hG : GG wF wF (tl G)) (hGs : ∀ i j, tl G i j = tl G j i)
    (hN : GG wG wF (tl Nk)) (k : F) (φ : Gp) :
    T3.mk (fun m => S.cutY G Nk k φ m) = (VD.ofS S wF wG supp CC).Y (tl G) (tl Nk) k φ :=
  T3.ext fun n => cutY_eq h hG hGs hN k φ n

theorem wardAbsConv_of (h : (VD.ofS S wF wG supp CC).Ok) (hp : (VD.ofS S wF wG supp CC).IsP (tl G) (tl Nk)) :
    YMFlow.M3.WardAbsConv S G Nk := by
  have hG := hp.G_gg
  have hN := hp.N_gg
  intro n
  refine ⟨fun i => ⟨abs_of_sm (tadG_sm h hG i) fun p => T3.coefProd_two _ _ n,
    abs_of_sm (tadN_sm h hN i) fun p => T3.coefProd_two _ _ n⟩, fun i j =>
    ⟨abs_of_sm (V_sm h hG i j) fun p => T3.coefProd_two _ _ n,
      abs_of_sm (SGSG_sm h hG i j) fun p => T3.coefProd_four _ _ _ _ n,
      abs_of_sm (E2_sm h hN i j) fun p => T3.coefProd_two _ _ n,
      abs_of_sm (NENE_sm h hN i j) fun p => T3.coefProd_four _ _ _ _ n⟩, fun k φ =>
    ⟨abs_of_sm (Y1_sm h hG hp.G_symm hN k φ) fun p => T3.coefProd_four _ _ _ _ n,
      abs_of_sm (Y2_sm h hG hp.G_symm k φ) fun p => T3.coefProd_two _ _ n⟩, fun φ => ?_, fun i φ => ⟨?_, ?_, ?_⟩⟩
  · refine summable_of_hasFiniteSupport ((supp φ).finite_toSet.subset fun i hi => ?_)
    by_contra hc
    refine hi ?_
    show |_| = (0 : ℝ)
    rw [T3.coefProd_two, show T3.mk (S.dV 0 ![] i φ) = 0 from h.D_supp φ i hc, zero_mul]
    exact abs_zero
  · refine summable_of_hasFiniteSupport ((supp φ).finite_toSet.subset fun j hj => ?_)
    by_contra hc
    refine hj ?_
    show |_| = (0 : ℝ)
    rw [T3.coefProd_two, show T3.mk (S.dV 0 ![] j φ) = 0 from h.D_supp φ j hc, mul_zero]
    exact abs_zero
  · refine abs_of_sm (n := n) (hp.KY h i φ).1 fun j => ?_
    rw [T3.coefProd_two, cutY_mk h hG hp.G_symm hN]
    rfl
  · refine summable_of_hasFiniteSupport ((supp φ).finite_toSet.subset fun k hk => ?_)
    by_contra hc
    refine hk ?_
    show |_| = (0 : ℝ)
    rw [T3.coefProd_two, show T3.mk (S.dV 1 ![i] k φ) = 0 from h.D1_supp φ i k hc, mul_zero]
    exact abs_zero

theorem tsum_supp {f : F → T3} {g : F → ℝ} {s : Finset F} {n : Fin 3} (e : ∀ i, g i = f i n)
    (h0 : ∀ i, i ∉ s → f i = 0) : ∑' i, g i = (∑ i ∈ s, f i) n := by
  rw [T3.finset_sum_apply, tsum_eq_sum (s := s) fun i hi => by rw [e, h0 i hi]; rfl]
  exact Finset.sum_congr rfl fun i _ => e i

theorem wardIds_of (h : (VD.ofS S wF wG supp CC).Ok) (hp : (VD.ofS S wF wG supp CC).IsP (tl G) (tl Nk)) :
    YMFlow.M3.WardIds S G Nk := by
  have hG := hp.G_gg
  have hN := hp.N_gg
  refine ⟨fun φ n => ?_, fun i φ n => ?_⟩
  · rw [tsum_supp (s := supp φ) (f := fun i => (VD.ofS S wF wG supp CC).D i φ *
        (VD.ofS S wF wG supp CC).P (tl G) (tl Nk) i) (n := n)
      (fun i => by rw [T3.coefProd_two, tadpole_mk h hG hN]; rfl) fun i hi => by rw [h.D_supp φ i hi, zero_mul]]
    exact congrArg (fun a : T3 => a n) (hp.ward1 h φ)
  · rw [tsum_supp (s := supp φ) (f := fun j => (VD.ofS S wF wG supp CC).Sig (tl G) (tl Nk) i j *
        (VD.ofS S wF wG supp CC).D j φ) (n := n)
      (fun i => by rw [T3.coefProd_two, cutSigma_mk h hG hN]; rfl) fun j hj => by rw [h.D_supp φ j hj, mul_zero]]
    rw [tsum_of_sm (n := n) (hp.KY h i φ).1 fun j => by
      rw [T3.coefProd_two, cutY_mk h hG hp.G_symm hN]; rfl]
    unfold YMFlow.M3.wardRg
    rw [tsum_supp (s := supp φ) (f := fun k => (VD.ofS S wF wG supp CC).P (tl G) (tl Nk) k *
        (VD.ofS S wF wG supp CC).D1 i k φ) (n := n)
      (fun i => by rw [T3.coefProd_two, tadpole_mk h hG hN]; rfl) fun j hj => by rw [h.D1_supp φ i j hj, mul_zero]]
    exact congrArg (fun a : T3 => a n) (hp.ward2 h i φ)

end YMFlow.Lib.Ward

namespace YMFlow.Lib.Ward

open scoped Matrix.Norms.Frobenius Topology
open Filter
open YMFlow
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

theorem sum_abs_inner_le (Y : Lie N) : ∑ γ, |inner ℝ (lieBasis N γ) Y| ≤ Fintype.card (LieIdx N) * ‖Y‖ := by
  have h : ∀ γ, |inner ℝ (lieBasis N γ) Y| ≤ ‖Y‖ := fun γ => by
    have := abs_real_inner_le_norm (lieBasis N γ) Y
    rwa [YMFlow.Lib.SUChart.norm_lieBasis, one_mul] at this
  calc ∑ γ, |inner ℝ (lieBasis N γ) Y| ≤ ∑ _γ : LieIdx N, ‖Y‖ := Finset.sum_le_sum fun γ _ => h γ
    _ = Fintype.card (LieIdx N) * ‖Y‖ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem cfB_le (X : Lie N) (x : Link ℤ × Lie N) (hx : ‖x.2‖ ≤ 1) {e : Link ℤ} {p : Pt ℤ × Finset (Link ℤ)}
    (he : e ∈ shiftLinks p.1 p.2) (hxp : x.1 ∈ shiftLinks p.1 p.2) :
    YMFlow.Lib.Taylor.cfB X x ≤ 3 * YMFlow.Lib.Taylor.cA (adMat X) * Fintype.card (LieIdx N) * (2 + |(e.1 0 : ℝ)| + 2 * (dOrigin p.2 : ℝ)) ^ 2 := by
  have h1 := YMFlow.Lib.Majorant.abs_kU_le x.1
  have h2 := YMFlow.Lib.Majorant.abs_coord_le_of_mem he hxp 0
  have h3 := sum_abs_inner_le x.2
  have hc := YMFlow.Lib.Taylor.cA_nonneg (adMat X)
  have hk : (1 + |YMFlow.Lib.Misc.kU (ptR x.1.1) (midpt x.1)|) ^ 2 ≤ (2 + |(e.1 0 : ℝ)| + 2 * (dOrigin p.2 : ℝ)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 2
  have h4 : ∑ γ, |inner ℝ (lieBasis N γ) x.2| ≤ Fintype.card (LieIdx N) :=
    h3.trans (by nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card (LieIdx N))])
  unfold YMFlow.Lib.Taylor.cfB
  calc 3 * (1 + |YMFlow.Lib.Misc.kU (ptR x.1.1) (midpt x.1)|) ^ 2 * YMFlow.Lib.Taylor.cA (adMat X) * ∑ γ, |inner ℝ (lieBasis N γ) x.2|
      ≤ 3 * (2 + |(e.1 0 : ℝ)| + 2 * (dOrigin p.2 : ℝ)) ^ 2 * YMFlow.Lib.Taylor.cA (adMat X) * Fintype.card (LieIdx N) := by
        gcongr
    _ = _ := by ring

open Classical in
/-- **The vertex bound with the majorant `YMFlow.Lib.Taylor.Mv`.** -/
theorem abs_tc_vertex_le' (W : LocalTerms N c Cj) (X : Lie N) (a : Link ℤ × Lie N) (l : List (Link ℤ × Lie N))
    (hY : ∀ i : Fin (a :: l).length, ‖((a :: l).get i).2‖ ≤ 1) (n : Fin 3) :
    |taylorCoeff n (fun t => ∑' p, YMFlow.Lib.Taylor.dD (YMFlow.Lib.Taylor.tTerm W X t p) 0 (a :: l))| ≤
      (Fintype.card (Fin (a :: l).length → LieIdx N) : ℝ) *
        ∑' p, (if YMFlow.Lib.Taylor.AllIn (a :: l) p then YMFlow.Lib.Taylor.Mv W X (a :: l).length a.1 p else 0) := by
  refine (YMFlow.Lib.Taylor.abs_tc_vertex_le W X a l n).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  rw [← tsum_mul_left]
  set L := (a :: l).length
  have hR0 : ∀ p, 0 ≤ (if YMFlow.Lib.Taylor.AllIn (a :: l) p then YMFlow.Lib.Taylor.Mv W X L a.1 p else 0) := fun p => by
    split_ifs
    · exact YMFlow.Lib.Taylor.Mv_nonneg W X L a.1 p
    · exact le_rfl
  have hRs : Summable fun p => (if YMFlow.Lib.Taylor.AllIn (a :: l) p then YMFlow.Lib.Taylor.Mv W X L a.1 p else 0) :=
    Summable.of_nonneg_of_le hR0 (fun p => by split_ifs <;> simp [YMFlow.Lib.Taylor.Mv_nonneg]) (YMFlow.Lib.Taylor.summable_Mv W X L a.1)
  have hP0 : 0 ≤ ∏ i, YMFlow.Lib.Taylor.cfB X ((a :: l).get i) := Finset.prod_nonneg fun i _ => YMFlow.Lib.Taylor.cfB_nonneg X _
  have hle : ∀ p, (∏ i, YMFlow.Lib.Taylor.cfB X ((a :: l).get i)) * (YMFlow.Lib.Taylor.vTa W X a l 0 p + YMFlow.Lib.Taylor.vTa W X a l 1 p + YMFlow.Lib.Taylor.vTa W X a l 2 p) ≤
      (if YMFlow.Lib.Taylor.AllIn (a :: l) p then YMFlow.Lib.Taylor.Mv W X L a.1 p else 0) := by
    intro p
    by_cases h : YMFlow.Lib.Taylor.AllIn (a :: l) p
    · simp only [YMFlow.Lib.Taylor.vTa, h, if_true]
      have ha : a.1 ∈ shiftLinks p.1 p.2 := h ⟨0, by simp⟩
      have hprod : ∏ i, YMFlow.Lib.Taylor.cfB X ((a :: l).get i) ≤ (3 * YMFlow.Lib.Taylor.cA (adMat X) * Fintype.card (LieIdx N) *
          (2 + |(a.1.1 0 : ℝ)| + 2 * (dOrigin p.2 : ℝ)) ^ 2) ^ L := by
        calc ∏ i, YMFlow.Lib.Taylor.cfB X ((a :: l).get i) ≤ ∏ _i : Fin L, (3 * YMFlow.Lib.Taylor.cA (adMat X) * Fintype.card (LieIdx N) *
              (2 + |(a.1.1 0 : ℝ)| + 2 * (dOrigin p.2 : ℝ)) ^ 2) :=
            Finset.prod_le_prod (fun i _ => YMFlow.Lib.Taylor.cfB_nonneg X _) fun i _ => cfB_le X _ (hY i) ha (h i)
          _ = _ := by rw [Finset.prod_const, Finset.card_fin]
      have hv : 0 ≤ YMFlow.Lib.Taylor.vT_Ward W X a L 0 p + YMFlow.Lib.Taylor.vT_Ward W X a L 1 p + YMFlow.Lib.Taylor.vT_Ward W X a L 2 p := by
        have := YMFlow.Lib.Taylor.vT_nonneg W X a L 0 p; have := YMFlow.Lib.Taylor.vT_nonneg W X a L 1 p; have := YMFlow.Lib.Taylor.vT_nonneg W X a L 2 p
        linarith
      calc (∏ i, YMFlow.Lib.Taylor.cfB X ((a :: l).get i)) * (YMFlow.Lib.Taylor.vT_Ward W X a L 0 p + YMFlow.Lib.Taylor.vT_Ward W X a L 1 p + YMFlow.Lib.Taylor.vT_Ward W X a L 2 p)
          ≤ (3 * YMFlow.Lib.Taylor.cA (adMat X) * Fintype.card (LieIdx N) *
              (2 + |(a.1.1 0 : ℝ)| + 2 * (dOrigin p.2 : ℝ)) ^ 2) ^ L *
              (YMFlow.Lib.Taylor.vT_Ward W X a L 0 p + YMFlow.Lib.Taylor.vT_Ward W X a L 1 p + YMFlow.Lib.Taylor.vT_Ward W X a L 2 p) := mul_le_mul_of_nonneg_right hprod hv
        _ = YMFlow.Lib.Taylor.Mv W X L a.1 p := by
            unfold YMFlow.Lib.Taylor.Mv
            rw [mul_pow, ← pow_mul, mul_comm 2 L]
            rfl
    · simp only [YMFlow.Lib.Taylor.vTa, h, if_false, add_zero, mul_zero, le_refl]
  have hLs : Summable fun p => (∏ i, YMFlow.Lib.Taylor.cfB X ((a :: l).get i)) *
      (YMFlow.Lib.Taylor.vTa W X a l 0 p + YMFlow.Lib.Taylor.vTa W X a l 1 p + YMFlow.Lib.Taylor.vTa W X a l 2 p) :=
    Summable.of_nonneg_of_le (fun p => mul_nonneg hP0 (by
      have := YMFlow.Lib.Taylor.vTa_nonneg W X a l 0 p; have := YMFlow.Lib.Taylor.vTa_nonneg W X a l 1 p; have := YMFlow.Lib.Taylor.vTa_nonneg W X a l 2 p
      linarith)) hle hRs
  exact Summable.tsum_le_tsum hle hLs hRs

theorem enorm4_le_sum_abs (x : Dir → ℝ) : enorm4 x ≤ ∑ k, |x k| := by
  unfold enorm4 esq
  rw [Real.sqrt_le_iff]
  refine ⟨Finset.sum_nonneg fun k _ => abs_nonneg _, ?_⟩
  simp only [Fin.sum_univ_four]
  have a0 := abs_nonneg (x 0); have a1 := abs_nonneg (x 1); have a2 := abs_nonneg (x 2)
  have a3 := abs_nonneg (x 3)
  rw [← sq_abs (x 0), ← sq_abs (x 1), ← sq_abs (x 2), ← sq_abs (x 3)]
  nlinarith [mul_nonneg a0 a1, mul_nonneg a0 a2, mul_nonneg a0 a3, mul_nonneg a1 a2, mul_nonneg a1 a3,
    mul_nonneg a2 a3]

/-- `Σ_k |(x_e)_k|`. -/
def l1L (e : Link ℤ) : ℝ := ∑ k, |(e.1 k : ℝ)|

theorem l1L_nonneg (e : Link ℤ) : 0 ≤ l1L e := Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem enorm4_midpt_le {x : Pt ℤ} {Y : Finset (Link ℤ)} {e f : Link ℤ} (he : e ∈ shiftLinks x Y)
    (hf : f ∈ shiftLinks x Y) : enorm4 (midpt f) ≤ l1L e + 8 * (dOrigin Y : ℝ) + 2 := by
  refine (enorm4_le_sum_abs _).trans ?_
  have hk : ∀ k, |midpt f k| ≤ |(e.1 k : ℝ)| + 2 * (dOrigin Y : ℝ) + 1 / 2 := fun k => by
    have h1 := YMFlow.Lib.Majorant.abs_coord_le_of_mem he hf k
    have h2 : |midpt f k| ≤ |(f.1 k : ℝ)| + 1 / 2 := by
      simp only [midpt, ptR, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
      rw [Pi.single_apply]; split_ifs <;> norm_num
    linarith
  calc ∑ k, |midpt f k| ≤ ∑ k : Dir, (|(e.1 k : ℝ)| + 2 * (dOrigin Y : ℝ) + 1 / 2) := Finset.sum_le_sum fun k _ => hk k
    _ = l1L e + 8 * (dOrigin Y : ℝ) + 2 := by
        simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, l1L]
        ring

end YMFlow.Lib.Ward

namespace YMFlow.Lib.Ward

variable {N : ℕ} {S S' S'' : Type}

/-- The weight `1 + |x|` of a label at the position `x`. -/
def wS (dS : SiteData S) (p : S × LieIdx N) : ℝ := 1 + enorm4 (dS.pos p.1)

theorem wS_one_le (dS : SiteData S) (p : S × LieIdx N) : 1 ≤ wS dS p := by
  unfold wS; linarith [YMFlow.Lib.Misc.enorm4_nonneg (dS.pos p.1)]

theorem n3_le_of (a : T3) (B : ℝ) (h : ∀ n, |a n| ≤ B) : n3 a ≤ 3 * B := by
  unfold n3; linarith [h 0, h 1, h 2]

theorem gg_of_poly {dS : SiteData S} {dS' : SiteData S'} {F : TKer N S S'} (h : F.PolyGrowth dS dS') :
    GG (wS dS) (wS dS') (tl F.lab) := by
  obtain ⟨C, hC, K, hK⟩ := YMFlow.Lib.Majorant.polyGrowth_nat h
  refine ⟨K, 3 * C, by positivity, fun p q => (n3_le_of _ _ fun n => (hK n p.1 q.1 p.2 q.2)).trans ?_⟩
  have a := YMFlow.Lib.Misc.enorm4_nonneg (dS.pos p.1)
  have b := YMFlow.Lib.Misc.enorm4_nonneg (dS'.pos q.1)
  have e : (1 + enorm4 (dS.pos p.1) + enorm4 (dS'.pos q.1)) ^ K ≤ wS dS p ^ K * wS dS' q ^ K := by
    rw [← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ K
    unfold wS; nlinarith [mul_nonneg a b]
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left e hC) (by norm_num)

end YMFlow.Lib.Ward

namespace YMFlow.Lib.Ward

variable {N : ℕ} {S S' S'' : Type}
variable {α : Type} {w : α → ℝ}

theorem nn_vg_vd (hw : IsWt w) {u u' : α → T3} (h : Vg w u) (h' : Vd w u') :
    Summable fun a => n3 (u a) * n3 (u' a) := by
  obtain ⟨K, C, hC, h1⟩ := h
  obtain ⟨D, hD, h2⟩ := h' (K + 6)
  refine (hw.summable_of (fun a => mul_nonneg (n3_nonneg _) (n3_nonneg _)) (C := C * D) fun a => ?_).1
  have p6 := (hw.pow_pos a 6).le
  calc n3 (u a) * n3 (u' a) * w a ^ 6 ≤ C * w a ^ K * n3 (u' a) * w a ^ 6 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (h1 a) (n3_nonneg _)) p6
    _ = C * (n3 (u' a) * w a ^ (K + 6)) := by ring
    _ ≤ C * D := mul_le_mul_of_nonneg_left (h2 a) hC

theorem nn_vd_vg (hw : IsWt w) {u u' : α → T3} (h : Vd w u) (h' : Vg w u') :
    Summable fun a => n3 (u a) * n3 (u' a) := by
  simpa only [mul_comm] using nn_vg_vd hw h' h

end YMFlow.Lib.Ward

namespace YMFlow.Lib.Ward

variable {N : ℕ} {S S' S'' : Type}

/-- The absolute convergence of the product `FG` label by label. -/
def NN (F : TKer N S S') (G : TKer N S' S'') : Prop :=
  ∀ p q, Summable fun r => n3 (tl F.lab p r) * n3 (tl G.lab r q)

end YMFlow.Lib.Ward

namespace YMFlow.Lib.Ward.NN

variable {N : ℕ} {S S' S'' : Type}

theorem pt {F : TKer N S S'} {G : TKer N S' S''} (h : NN F G) (a b : Fin 3) (p : S × LieIdx N)
    (q : S'' × LieIdx N) : Summable fun r : S' × LieIdx N => F a p.1 r.1 p.2 r.2 * G b r.1 q.1 r.2 q.2 := by
  refine Summable.of_norm_bounded (h p q) fun r => ?_
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul (abs_le_n3 (tl F.lab p r) a) (abs_le_n3 (tl G.lab r q) b) (abs_nonneg _) (n3_nonneg _)

theorem mulSummable {F : TKer N S S'} {G : TKer N S' S''} (h : NN F G) : F.MulSummable G := by
  intro a b s s'' α β
  have h1 := (h.pt a b (s, α) (s'', β)).prod
  simp only [tsum_fintype] at h1
  exact h1.congr fun s' => (Matrix.mul_apply).symm

/-- **The product of kernels is the product of the matrices over `T3`.** -/
theorem mul_lab {F : TKer N S S'} {G : TKer N S' S''} (h : NN F G) :
    tl (F.mul G).lab = mm (tl F.lab) (tl G.lab) := by
  funext p q
  obtain ⟨s, α⟩ := p
  obtain ⟨s'', β⟩ := q
  have hsm : Sm fun r => tl F.lab (s, α) r * tl G.lab r (s'', β) :=
    Sm.of_le (h (s, α) (s'', β)) fun r => n3_mul_le _ _
  have e1 : ∀ a b : Fin 3, (∑' s', F a s s' * G b s' s'') α β =
      ∑' r : S' × LieIdx N, F a s r.1 α r.2 * G b r.1 s'' r.2 β := fun a b => by
    have hs : Summable fun s' => F a s s' * G b s' s'' :=
      Pi.summable.2 fun i => Pi.summable.2 fun j => h.mulSummable a b s s'' i j
    have t1 : (∑' s', F a s s' * G b s' s'') α β = ∑' s', (F a s s' * G b s' s'') α β :=
      (congrFun (tsum_apply (f := fun s' => (F a s s' * G b s' s'' : LieIdx N → LieIdx N → ℝ)) hs) β).trans
        (tsum_apply (Pi.summable.1 hs α))
    rw [t1, (h.pt a b (s, α) (s'', β)).tsum_prod' fun s' => Summable.of_finite]
    exact tsum_congr fun s' => by rw [tsum_fintype, Matrix.mul_apply]
  have e2 : ∀ n : Fin 3, mm (tl F.lab) (tl G.lab) (s, α) (s'', β) n =
      ∑ a : Fin 3, ∑ b : Fin 3, if (a : ℕ) + b = n then ∑' r : S' × LieIdx N, F a s r.1 α r.2 * G b r.1 s'' r.2 β
        else 0 := fun n => by
    have hp := h.pt (p := (s, α)) (q := (s'', β))
    show (∑' r, tl F.lab (s, α) r * tl G.lab r (s'', β)) n = _
    rw [← hsm.coef n]
    fin_cases n
    · simp only [Fin.sum_univ_three]
      simp
      rfl
    · simp only [Fin.sum_univ_three]
      simp
      rw [← (hp 0 1).tsum_add (hp 1 0)]
      rfl
    · simp only [Fin.sum_univ_three]
      simp
      rw [add_assoc, ← (hp 1 1).tsum_add (hp 2 0), ← (hp 0 2).tsum_add ((hp 1 1).add (hp 2 0))]
      refine tsum_congr fun r => ?_
      show (tl F.lab (s, α) r * tl G.lab r (s'', β)) 2 = _
      rw [T3.mul_apply2]
      exact add_assoc _ _ _
  refine T3.ext fun n => ?_
  rw [e2]
  show (F.mul G) n s s'' α β = _
  unfold TKer.mul
  rw [Matrix.sum_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.sum_apply]
  refine Finset.sum_congr rfl fun b _ => ?_
  split_ifs
  · exact e1 a b
  · rfl

end YMFlow.Lib.Ward.NN

namespace YMFlow.Lib.Ward

variable {N : ℕ} {S S' S'' : Type}

theorem adj_lab (F : TKer N S S') : tl F.adj.lab = tp (tl F.lab) := rfl

theorem one_lab {_ : DecidableEq S} {_ : DecidableEq (S × LieIdx N)} :
    tl (TKer.one : TKer N S S).lab = I3 := by
  funext p q
  obtain ⟨s, α⟩ := p
  obtain ⟨s', β⟩ := q
  refine T3.ext fun n => ?_
  show (if n = 0 ∧ s = s' then (1 : LieEnd N) else 0) α β = (if (s, α) = (s', β) then (1 : T3) else 0) n
  by_cases h : s = s'
  · subst h
    by_cases h2 : α = β
    · subst h2
      fin_cases n
      · simp; rfl
      · simp; rfl
      · simp; rfl
    · fin_cases n <;> simp [h2]
  · simp [h]

end YMFlow.Lib.Ward

namespace YMFlow.Lib.Ward

variable {N : ℕ} {S S' : Type}

/-- The block of the translation by `u` at the site `s`. -/
def Rm (X : Lie N) (dS : SiteData S) (u : Pt ℤ) (s : S) : Matrix (LieIdx N) (LieIdx N) T3 :=
  (eM X u (dS.pos s)).transpose

theorem Rm_l (X : Lie N) (dS : SiteData S) (u : Pt ℤ) (s : S) : (Rm X dS u s).transpose * Rm X dS u s = 1 := by
  unfold Rm; rw [Matrix.transpose_transpose]; exact eM_mul_transpose X u _

/-- The covariance of a kernel block by block. -/
theorem mag_blk (X : Lie N) {Lu : Pt ℤ → Prop} {dS : SiteData S} {dS' : SiteData S'} {F : TKer N S S'}
    (hF : F.CommMagneticBy X Lu dS dS') {u : Pt ℤ} (hu : Lu u) (s : S) (s' : S') :
    blk (tl F.lab) s s' = eM X u (dS.pos s) * blk (tl F.lab) (dS.shift u s) (dS'.shift u s') *
      (eM X u (dS'.pos s')).transpose := by
  funext α β
  refine T3.ext fun n => ?_
  have h := hF u hu n s s' α β
  have e : (fun t => (magPhase X t ((u 0 : ℝ) * dS.pos s 1) * F.eval t (dS.shift u s) (dS'.shift u s') *
      magPhase X t (-((u 0 : ℝ) * dS'.pos s' 1))) α β) =
      fun t => ∑ d, (∑ c, YMFlow.Lib.Taylor.phT X t u (dS.pos s) α c * F.eval t (dS.shift u s) (dS'.shift u s') c d) *
        YMFlow.Lib.Taylor.phT X t u (dS'.pos s') β d := by
    funext t
    rw [magPhase_eq, magPhase_neg_eq, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun d _ => by rw [Matrix.mul_apply]; rfl
  rw [e, ← tT_apply] at h
  refine h.symm.trans (congrArg (fun a : T3 => a n) ?_)
  have c1 : ∀ d c, ContDiffAt ℝ 2 (fun t => YMFlow.Lib.Taylor.phT X t u (dS.pos s) α c *
      F.eval t (dS.shift u s) (dS'.shift u s') c d) 0 := fun d c =>
    (contDiff_phT X u _ α c).contDiffAt.mul (contDiff_eval F _ _ c d).contDiffAt
  have c2 : ∀ d, ContDiffAt ℝ 2 (fun t => ∑ c, YMFlow.Lib.Taylor.phT X t u (dS.pos s) α c *
      F.eval t (dS.shift u s) (dS'.shift u s') c d) 0 := fun d => ContDiffAt.sum fun c _ => c1 d c
  rw [tT_sum _ _ fun d => (c2 d).mul (contDiff_phT X u _ β d).contDiffAt, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [tT_mul (c2 d) (contDiff_phT X u _ β d).contDiffAt, tT_sum _ _ (c1 d), Matrix.mul_apply]
  refine congrArg₂ (· * ·) (Finset.sum_congr rfl fun c _ => ?_) rfl
  rw [tT_mul (contDiff_phT X u _ α c).contDiffAt (contDiff_eval F _ _ c d).contDiffAt, tT_eval]
  rfl

/-- Covariance from the blocks. -/
theorem itw_of_blk {Fs Gs I : Type} [Fintype I] {sh : Fs → Fs} {sg : Gs → Gs} (hsh : Function.Bijective sh)
    {R : Fs → Matrix I I T3} {R' : Gs → Matrix I I T3} {A' A : Fs × I → Gs × I → T3}
    (h : ∀ s s', blk A' (sh s) (sg s') * R' s' = R s * blk A s s') : Itw (Um sh R) (Um sg R') A' A := by
  funext p q
  obtain ⟨p, a⟩ := p
  obtain ⟨s', b⟩ := q
  obtain ⟨s, rfl⟩ := hsh.2 p
  rw [mm_Um, Um_mm hsh.1]
  exact congrFun (congrFun (h s s') a) b

/-- **A kernel which commutes with the magnetic translations is covariant.** -/
theorem mag_itw (X : Lie N) {Lu : Pt ℤ → Prop} {dS : SiteData S} {dS' : SiteData S'} {F : TKer N S S'}
    (hF : F.CommMagneticBy X Lu dS dS') {u : Pt ℤ} (hu : Lu u) (hb : Function.Bijective (dS.shift u)) :
    Itw (Um (dS.shift u) (Rm X dS u)) (Um (dS'.shift u) (Rm X dS' u)) (tl F.lab) (tl F.lab) := by
  refine itw_of_blk hb fun s s' => ?_
  rw [mag_blk X hF hu s s']
  unfold Rm
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, eM_transpose_mul, Matrix.one_mul]

theorem n3_tT_ex (A : LieEnd N) (k : ℝ) (α γ : LieIdx N) : n3 (tT fun t => YMFlow.Lib.SUChart.ex A (k * t) α γ) ≤
    3 * (1 + |k|) ^ 2 * YMFlow.Lib.Taylor.cA A := by
  have hc := YMFlow.Lib.Taylor.cA_nonneg A
  have hk : (1 : ℝ) ≤ 1 + |k| := by linarith [abs_nonneg k]
  have h : ∀ n : Fin 3, |tT (fun t => YMFlow.Lib.SUChart.ex A (k * t) α γ) n| ≤ (1 + |k|) ^ 2 * YMFlow.Lib.Taylor.cA A := fun n => by
    rw [tT_apply, YMFlow.Lib.Taylor.taylorCoeff_ex_entry, abs_div, abs_mul, abs_pow]
    have h1 : |k| ^ (n : ℕ) ≤ (1 + |k|) ^ 2 :=
      (pow_le_pow_left₀ (abs_nonneg k) (by linarith) _).trans (pow_le_pow_right₀ hk (by omega))
    have h2 := YMFlow.Lib.Taylor.abs_pow_entry_le A (show (n : ℕ) ≤ 2 by omega) α γ
    have h3 : (1 : ℝ) ≤ |((n : ℕ).factorial : ℝ)| := by
      rw [abs_of_nonneg (by positivity)]; exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero _)
    refine (div_le_self (by positivity) h3).trans (mul_le_mul h1 h2 (abs_nonneg _) (by positivity))
  exact (n3_le_of _ _ h).trans (le_of_eq (by ring))

theorem n3_eM_le (X : Lie N) (u : Pt ℤ) (y : Dir → ℝ) (a b : LieIdx N) :
    n3 (eM X u y a b) ≤ 3 * (1 + |(u 0 : ℝ)|) ^ 2 * YMFlow.Lib.Taylor.cA (adMat X) * (1 + enorm4 y) ^ 2 := by
  have e : eM X u y a b = tT fun t => YMFlow.Lib.SUChart.ex (adMat X) (((u 0 : ℝ) * y 1) * t) a b :=
    congrArg tT (funext fun t => by rw [phT_eq_ex])
  rw [e]
  refine (n3_tT_ex _ _ _ _).trans ?_
  have h1 : 1 + |(u 0 : ℝ) * y 1| ≤ (1 + |(u 0 : ℝ)|) * (1 + enorm4 y) := by
    rw [abs_mul]
    nlinarith [abs_nonneg (u 0 : ℝ), abs_nonneg (y 1), YMFlow.Lib.Misc.abs_le_enorm4 y 1, YMFlow.Lib.Misc.enorm4_nonneg y,
      mul_le_mul_of_nonneg_left (YMFlow.Lib.Misc.abs_le_enorm4 y 1) (abs_nonneg (u 0 : ℝ))]
  have h2 := pow_le_pow_left₀ (by positivity) h1 2
  have hc := YMFlow.Lib.Taylor.cA_nonneg (adMat X)
  calc 3 * (1 + |(u 0 : ℝ) * y 1|) ^ 2 * YMFlow.Lib.Taylor.cA (adMat X) ≤
      3 * ((1 + |(u 0 : ℝ)|) * (1 + enorm4 y)) ^ 2 * YMFlow.Lib.Taylor.cA (adMat X) := by gcongr
    _ = _ := by ring

/-- `1 + |x - y|`. -/
def dd (x y : Dir → ℝ) : ℝ := 1 + enorm4 (x - y)

theorem one_le_dd (x y : Dir → ℝ) : 1 ≤ dd x y := by unfold dd; linarith [YMFlow.Lib.Misc.enorm4_nonneg (x - y)]

theorem dd_comm (x y : Dir → ℝ) : dd x y = dd y x := by
  unfold dd; rw [← YMFlow.Lib.Taylor.enorm4_neg (x - y), neg_sub]

/-- `1 + |y| ≤ (1 + |x|)(1 + |x - y|)`. -/
theorem w_le_dd (x y : Dir → ℝ) : 1 + enorm4 y ≤ (1 + enorm4 x) * dd x y := by
  have h : enorm4 y ≤ enorm4 x + enorm4 (x - y) := by
    have := YMFlow.Lib.Taylor.enorm4_add_le x (-(x - y))
    rw [YMFlow.Lib.Taylor.enorm4_neg] at this
    have e : x + -(x - y) = y := by abel
    rwa [e] at this
  unfold dd
  nlinarith [mul_nonneg (YMFlow.Lib.Misc.enorm4_nonneg x) (YMFlow.Lib.Misc.enorm4_nonneg (x - y))]

theorem dd_tri (x y z : Dir → ℝ) : dd x z ≤ dd x y * dd y z := by
  have h := YMFlow.Lib.Taylor.enorm4_add_le (x - y) (y - z)
  have e : x - y + (y - z) = x - z := by abel
  rw [e] at h
  unfold dd
  nlinarith [mul_nonneg (YMFlow.Lib.Misc.enorm4_nonneg (x - y)) (YMFlow.Lib.Misc.enorm4_nonneg (y - z))]

end YMFlow.Lib.Ward

namespace YMFlow.Lib.Ward

variable {N : ℕ}

theorem summable_h : Summable fun n : ℤ => (1 + |(n : ℝ)|) ^ (-(3 / 2 : ℝ)) := by
  have h1 : Summable fun n : ℤ => |(n : ℝ)| ^ (-(3 / 2 : ℝ)) := Real.summable_abs_int_rpow (by norm_num)
  have h2 : Summable fun n : ℤ => if n = 0 then (1 : ℝ) else 0 := (hasSum_ite_eq (0 : ℤ) (1 : ℝ)).summable
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) (h1.add h2)
  by_cases hn : n = 0
  · subst hn
    simp only [Int.cast_zero, abs_zero, add_zero, Real.one_rpow, if_true]
    linarith [Real.rpow_nonneg (le_refl (0 : ℝ)) (-(3 / 2 : ℝ))]
  · rw [if_neg hn, add_zero]
    have hp : 0 < |(n : ℝ)| := abs_pos.2 (Int.cast_ne_zero.2 hn)
    exact Real.rpow_le_rpow_of_nonpos hp (by linarith) (by norm_num)

/-- `ℤ⁴` as a product. -/
def z4E : Pt ℤ ≃ ℤ × ℤ × ℤ × ℤ where
  toFun x := (x 0, x 1, x 2, x 3)
  invFun q := ![q.1, q.2.1, q.2.2.1, q.2.2.2]
  left_inv p := by funext i; fin_cases i <;> rfl
  right_inv _ := rfl

theorem summable_pt : Summable fun x : Pt ℤ => ((1 + enorm4 (ptR x)) ^ 6)⁻¹ := by
  let h : ℤ → ℝ := fun n => (1 + |(n : ℝ)|) ^ (-(3 / 2 : ℝ))
  have h0 : ∀ n, 0 ≤ h n := fun n => by positivity
  have s : Summable h := summable_h
  have s4 : Summable fun q : ℤ × ℤ × ℤ × ℤ => h q.1 * (h q.2.1 * (h q.2.2.1 * h q.2.2.2)) :=
    s.mul_of_nonneg (s.mul_of_nonneg (s.mul_of_nonneg s h0 h0) h0 fun p => mul_nonneg (h0 _) (h0 _)) h0
      fun p => mul_nonneg (h0 _) (mul_nonneg (h0 _) (h0 _))
  refine Summable.of_nonneg_of_le (fun x => by have := YMFlow.Lib.Misc.enorm4_nonneg (ptR x); positivity) (fun x => ?_)
    ((z4E.summable_iff).2 s4)
  show _ ≤ h (x 0) * (h (x 1) * (h (x 2) * h (x 3)))
  have e0 := YMFlow.Lib.Misc.enorm4_nonneg (ptR x)
  have hp : 0 < 1 + enorm4 (ptR x) := by linarith
  have k : ∀ i, (1 + enorm4 (ptR x)) ^ (-(3 / 2 : ℝ)) ≤ h (x i) := fun i =>
    Real.rpow_le_rpow_of_nonpos (by positivity) (add_le_add_right (YMFlow.Lib.Misc.abs_le_enorm4 (ptR x) i) 1) (by norm_num)
  have hh : 0 ≤ (1 + enorm4 (ptR x)) ^ (-(3 / 2 : ℝ)) := by positivity
  have e : ((1 + enorm4 (ptR x)) ^ 6)⁻¹ = (1 + enorm4 (ptR x)) ^ (-(3 / 2 : ℝ)) * ((1 + enorm4 (ptR x)) ^ (-(3 / 2 : ℝ)) *
      ((1 + enorm4 (ptR x)) ^ (-(3 / 2 : ℝ)) * (1 + enorm4 (ptR x)) ^ (-(3 / 2 : ℝ)))) := by
    rw [← Real.rpow_add hp, ← Real.rpow_add hp, ← Real.rpow_add hp, ← Real.rpow_natCast, ← Real.rpow_neg hp.le]
    norm_num
  rw [e]
  exact mul_le_mul (k 0) (mul_le_mul (k 1) (mul_le_mul (k 2) (k 3) hh (h0 _)) (by positivity) (h0 _))
    (by positivity) (h0 _)

end YMFlow.Lib.Ward
