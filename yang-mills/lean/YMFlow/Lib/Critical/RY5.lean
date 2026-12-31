module

public import YMFlow.Lib.Laplace.RQ8
public import YMFlow.Lib.Critical.Critical01
public import YMFlow.Lib.Torus.Torus08
public import YMFlow.Lib.OneStep.OneStep01
public import YMFlow.Lib.Series.Series01
public import YMFlow.Lib.Misc.Misc16
public import YMFlow.Lib.Series.Series02
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import YMFlow.Lib.Torus.Torus06
public import YMFlow.Lib.Taylor.Taylor21
public import YMFlow.Lib.SUChart.SUChart04
public import YMFlow.Lib.SUChart.SUChart05
public import YMFlow.Lib.Poly.Poly02
public import YMFlow.Paper.Defs.AppBGraph
public import YMFlow.Lib.Laplace.RQ12
public import YMFlow.Lib.Graphs.Graphs01
public import YMFlow.Lib.Misc.Misc14
public import YMFlow.Lib.Taylor.Taylor29
public import YMFlow.Lib.Taylor.Taylor26
public import YMFlow.Lib.Critical.Critical03
public import YMFlow.Lib.Taylor.Taylor13
public import YMFlow.Paper.Defs.AppBGraph2
public import YMFlow.Paper.Defs.S11Crit
public import YMFlow.Lib.Taylor.Taylor08
public import YMFlow.Lib.SUChart.SUChart07
public import YMFlow.M1.Defs.GaussPoly
public import YMFlow.M1.Defs.Derivs
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import YMFlow.Lib.LatticeSym.LatticeSym01
public import YMFlow.Lib.Ward.RL1
public import YMFlow.M1.Defs.Event
public import YMFlow.Lib.Critical.Critical05
public import YMFlow.Lib.Resolvent.Resolvent03
public import YMFlow.Lib.SUChart.SUChart06
public import YMFlow.M2.Statements.Heat
public import YMFlow.Lib.Torus.Torus03
public import YMFlow.Lib.LatticeSym.LatticeSym03
public import YMFlow.M2.Statements.OneLoop
public import YMFlow.Lib.LatticeSym.LatticeSym02
public import YMFlow.Lib.Graphs.Graphs05
public import YMFlow.Lib.Ward.Ward06
public import YMFlow.Lib.Misc.Misc05
public import YMFlow.Lib.Laplace.Laplace03
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.Algebra.Order.Antidiag.Finsupp
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import YMFlow.Lib.Critical.RY4

/-!
# YMFlow.Lib.Critical.RY5

Library subject `Critical`: shared declarations and the proof
declarations they need, copied here unchanged except for their names. Sources:

- `YMFlow.M3.Proofs.FieldEnergyS.RhoT`
- `YMFlow.M3.Proofs.FieldEnergyS.RhoV`
- `YMFlow.M3.Proofs.FieldEnergyS.RhoL`
- `YMFlow.M3.Proofs.FieldEnergyS.VData`
- `YMFlow.M3.Proofs.FieldEnergyS.CellV`
-/

@[expose] public section

noncomputable section

-- from `YMFlow.M3.Proofs.FieldEnergyS.RhoT`
section

open Filter Topology
open scoped Classical

namespace YMFlow.Lib.Critical
open YMFlow.Lib.Taylor (Gc gρ XB)
open YMFlow.Lib.OneStep (piX)

variable {N : ℕ} {ε : ℝ}

/-- The fields on the ball around a coarse link. -/
abbrev XL (K : Construction N ε) : Type := XB K → Lie N

/-- A coarse term as a function of the coarse field and of two fine fields. -/
def rhoG (K : Construction N ε) (i : Dir) (x : Lie N × (XL K × XL K)) : ℝ := Gc (gρ K (expSU x.1) i) (XB K) 1 x.2

/-- One fine field: the library's function `Hq`. -/
theorem gρ_Hq (K : Construction N ε) (i : Dir) (v : Lie N) (w : XL K) :
    gρ K (expSU v) i (expMul (extendZero (XB K) w) 1) = YMFlow.Lib.Torus.Hq K i (w, v) := by
  have hN : 0 < N := by have := K.two_le_N; omega
  unfold gρ
  rw [YMFlow.Lib.Torus.rho_mul_inv_eq hN]
  unfold YMFlow.Lib.Torus.Hq
  rw [show ∑ j : YMFlow.Lib.Misc.Idx N, YMFlow.Lib.Torus.ucomp K i j (w, v) ^ 2 =
    ∑ s, ∑ t, ‖YMFlow.Lib.Torus.phiE K i (w, v) s t‖ ^ 2 from YMFlow.Lib.Torus.sum_comp_sq _]
  rfl

theorem contDiffAt_rhoG (H : HaarChart N) (K : Construction N ε) (i : Dir) (k : ℕ) : ContDiffAt ℝ k (rhoG K i) 0 := by
  obtain ⟨L, hLc, hL⟩ := YMFlow.Lib.Taylor.exists_lgk (N := N) k
  obtain ⟨δ, hδ, hnear⟩ := YMFlow.Lib.Taylor.gc_eq_near hL
  have heq : rhoG K i =ᶠ[𝓝 0] fun x => YMFlow.Lib.Torus.Hq K i (YMFlow.Lib.Taylor.muL L (XB K) x.2, x.1) := by
    filter_upwards [Metric.ball_mem_nhds (0 : Lie N × (XL K × XL K)) hδ] with x hx
    have h1 : ‖x.2‖ < δ := (norm_snd_le x).trans_lt (by simpa using hx)
    rw [← gρ_Hq]
    exact hnear (XB K) (gρ K (expSU x.1) i) (YMFlow.Lib.Taylor.dep_gρ K _ i) 1 x.2 h1
  have h0 : (YMFlow.Lib.Taylor.muL L (XB K) (0 : Lie N × (XL K × XL K)).2, (0 : Lie N × (XL K × XL K)).1) = 0 :=
    Prod.ext (YMFlow.Lib.Taylor.muL_zero hL (XB K)) rfl
  have h2 : ContDiffAt ℝ k (YMFlow.Lib.Torus.Hq K i)
      (YMFlow.Lib.Taylor.muL L (XB K) (0 : Lie N × (XL K × XL K)).2, (0 : Lie N × (XL K × XL K)).1) := by
    rw [h0]
    refine (YMFlow.Lib.Laplace.contDiffAt_Hq H K i 0 ?_).of_le (by exact_mod_cast le_top)
    have := K.δ₀_pos
    simp only [Prod.fst_zero, norm_zero]; positivity
  refine ContDiffAt.congr_of_eventuallyEq ?_ heq
  exact ContDiffAt.comp (g := YMFlow.Lib.Torus.Hq K i) (0 : Lie N × (XL K × XL K)) h2
    ((((YMFlow.Lib.Taylor.contDiff_muL hLc (XB K)).comp contDiff_snd).contDiffAt).prodMk contDiffAt_fst)

/-- The derivative of order `d` of a coarse term in the first fine field. -/
def phR (K : Construction N ε) (i : Dir) {d : ℕ} (β : Fin d → XL K × XL K) (x : Lie N × XL K) : ℝ :=
  iteratedFDeriv ℝ d (rhoG K i) (x.1, (0, x.2)) fun r => (0, β r)

section Generic

variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Multilinear maps depending on a parameter, at fixed arguments. -/
theorem eval_jet {d j : ℕ} {T : E → ContinuousMultilinearMap ℝ (fun _ : Fin d => G) ℝ} {x : E} (h : ContDiffAt ℝ j T x)
    (v : Fin d → G) : ContDiffAt ℝ j (fun y => T y v) x ∧
      ‖iteratedFDeriv ℝ j (fun y => T y v) x‖ ≤ ‖iteratedFDeriv ℝ j T x‖ * ∏ r, ‖v r‖ := by
  set Λ := ContinuousMultilinearMap.apply ℝ (fun _ : Fin d => G) ℝ v
  have hΛ : ‖Λ‖ ≤ ∏ r, ‖v r‖ :=
    ContinuousLinearMap.opNorm_le_bound _ (Finset.prod_nonneg fun _ _ => norm_nonneg _) fun M => by
      rw [mul_comm]; exact M.le_opNorm v
  have he : (fun y => T y v) = Λ ∘ T := rfl
  rw [he]
  refine ⟨Λ.contDiff.contDiffAt.comp x h, (Λ.norm_iteratedFDeriv_comp_left h le_rfl).trans ?_⟩
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left hΛ (norm_nonneg _)

/-- Finitely many functions with two derivatives at `0` have them near `0` with one bound. -/
theorem jets_near {ι : Type} [Fintype ι] {T : ι → E → G} (hT : ∀ i, ContDiffAt ℝ (2 : ℕ) (T i) 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ x in 𝓝 (0 : E), ∀ i, ∀ j : ℕ, j ≤ 2 →
      ContDiffAt ℝ j (T i) x ∧ ‖iteratedFDeriv ℝ j (T i) x‖ ≤ C := by
  refine ⟨∑ i, ∑ j : Fin 3, (‖iteratedFDeriv ℝ (j : ℕ) (T i) 0‖ + 1), by positivity, eventually_all.2 fun i => ?_⟩
  have h1 : ∀ᶠ x in 𝓝 (0 : E), ∀ j : Fin 3,
      ‖iteratedFDeriv ℝ (j : ℕ) (T i) x‖ < ‖iteratedFDeriv ℝ (j : ℕ) (T i) 0‖ + 1 := eventually_all.2 fun j => by
    have h2 : ContinuousAt (iteratedFDeriv ℝ (j : ℕ) (T i)) 0 :=
      ((hT i).iteratedFDeriv_right (m := 0) (by rw [zero_add]; exact_mod_cast Nat.lt_succ_iff.1 j.2)).continuousAt
    exact h2.norm.eventually (gt_mem_nhds (lt_add_one _))
  filter_upwards [h1, (hT i).eventually (by simp)] with x h3 h4 j hj
  refine ⟨h4.of_le (by exact_mod_cast hj), (h3 ⟨j, by omega⟩).le.trans ?_⟩
  refine (Finset.single_le_sum (f := fun j : Fin 3 => ‖iteratedFDeriv ℝ (j : ℕ) (T i) 0‖ + 1)
    (fun _ _ => by positivity) (Finset.mem_univ _)).trans ?_
  exact Finset.single_le_sum (f := fun i => ∑ j : Fin 3, (‖iteratedFDeriv ℝ (j : ℕ) (T i) 0‖ + 1))
    (fun _ _ => by positivity) (Finset.mem_univ i)

end Generic

/-- **The coarse terms: smoothness and bounds near `0`.** -/
theorem rho_consts (H : HaarChart N) (K : Construction N ε) (d : ℕ) : ∃ δ C : ℝ, 0 < δ ∧ 0 ≤ C ∧
    ∀ (i : Dir) (x : Lie N × XL K), ‖x‖ < δ → ContDiffAt ℝ d (rhoG K i) (x.1, (0, x.2)) ∧
      ∀ (β : Fin d → XL K × XL K) (j : ℕ), j ≤ 2 → ContDiffAt ℝ j (phR K i β) x ∧
        ‖iteratedFDeriv ℝ j (phR K i β) x‖ ≤ C * ∏ r, ‖β r‖ := by
  set J : Lie N × XL K →L[ℝ] Lie N × (XL K × XL K) :=
    (ContinuousLinearMap.fst ℝ _ _).prod ((0 : Lie N × XL K →L[ℝ] XL K).prod (ContinuousLinearMap.snd ℝ _ _))
  have hT : ∀ i, ContDiffAt ℝ (2 : ℕ) (fun x => iteratedFDeriv ℝ d (rhoG K i) (J x)) 0 := fun i => by
    have h1 : ContDiffAt ℝ (2 : ℕ) (iteratedFDeriv ℝ d (rhoG K i)) (J 0) := by
      rw [map_zero]
      exact (contDiffAt_rhoG H K i (2 + d)).iteratedFDeriv_right (by push_cast; exact le_rfl)
    exact h1.comp 0 J.contDiff.contDiffAt
  obtain ⟨C, hC, hev⟩ := jets_near hT
  have h1 : ∀ᶠ x in 𝓝 (0 : Lie N × XL K), ∀ i, ContDiffAt ℝ d (rhoG K i) (J x) := eventually_all.2 fun i => by
    have h0 := (contDiffAt_rhoG H K i d).eventually (by simp)
    rw [← map_zero J] at h0
    exact J.continuous.continuousAt.eventually h0
  obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff_ball.1 (h1.and hev)
  refine ⟨δ, C, hδ, hC, fun i x hx => ?_⟩
  obtain ⟨h2, h3⟩ := hb x (by simpa using hx)
  refine ⟨h2 i, fun β j hj => ?_⟩
  obtain ⟨h4, h5⟩ := eval_jet (h3 i j hj).1 fun r => ((0 : Lie N), β r)
  refine ⟨h4, h5.trans ?_⟩
  have hβ : ∀ r, ‖((0 : Lie N), β r)‖ = ‖β r‖ := fun r => by
    rw [Prod.norm_def, norm_zero]; exact max_eq_right (norm_nonneg _)
  simp only [hβ]
  exact mul_le_mul_of_nonneg_right (h3 i j hj).2 (Finset.prod_nonneg fun _ _ => norm_nonneg _)

/-! ## The coarse terms on a torus -/

section Torus

variable (K : Construction N ε) {Lc Lf : ℕ+} (hL : (Lf : ℕ) = K.b * Lc)

theorem coarseZ_liftPt {b : ℕ} (hL : (Lf : ℕ) = b * Lc) (y : Pt (Torus Lc)) :
    coarseZ b (liftPt y) = liftPt (coarsePt hL y) := by
  funext α
  simp only [coarseZ, liftPt, YMFlow.Lib.Critical.val_coarsePt]
  push_cast; rfl

/-- A coarse term of `Φ(exp(A)exp(B), exp(C))`. -/
theorem rho_term_eq (A B : Field (Torus Lf) (Lie N)) (v : Lie N) (f : Link (Torus Lc)) :
    rho (expSU v * (K.qLocal (expMul A (expField B)) f)⁻¹) =
      rhoG K f.2 (v, (piX (coarsePt hL f.1) (XB K) A, piX (coarsePt hL f.1) (XB K) B)) := by
  unfold rhoG Gc gρ Construction.qLocal
  congr 3
  refine YMFlow.Lib.Taylor.dep_q K f.2 _ _ fun l hl => ?_
  have hl' : l ∈ XB K := hl
  simp only [translate, periodic, expMul, extendZero, dif_pos hl', YMFlow.Lib.OneStep.piX_apply, Pi.one_apply, mul_one,
    expField, coarseZ_liftPt hL]

/-- The derivatives of a coarse term. -/
theorem rho_term_dir (B : Field (Torus Lf) (Lie N)) (v : Lie N) (f : Link (Torus Lc)) {d : ℕ}
    (es : Fin d → Link (Torus Lf)) (Ys : Fin d → Lie N)
    (hD : ContDiffAt ℝ d (rhoG K f.2) (v, (0, piX (coarsePt hL f.1) (XB K) B))) :
    ContDiffAt ℝ d (fun t : Fin d → ℝ => rho (expSU v * (K.qLocal (expMul (0 + ∑ r, t r • atLink (es r) (Ys r))
      (expField B)) f)⁻¹)) 0 ∧
    dirDeriv (fun A => rho (expSU v * (K.qLocal (expMul A (expField B)) f)⁻¹)) 0 es Ys =
      phR K f.2 (bT (coarsePt hL f.1) (XB K) es Ys) (v, piX (coarsePt hL f.1) (XB K) B) := by
  set x := coarsePt hL f.1
  set Λ : (Fin d → ℝ) →L[ℝ] Lie N × (XL K × XL K) :=
    (ContinuousLinearMap.inr ℝ (Lie N) (XL K × XL K)).comp
      ((ContinuousLinearMap.inl ℝ (XL K) (XL K)).comp ((piX x (XB K)).comp (sliceT es Ys)))
  have hf : (fun t : Fin d → ℝ => rho (expSU v * (K.qLocal (expMul (0 + ∑ r, t r • atLink (es r) (Ys r))
      (expField B)) f)⁻¹)) = fun t => rhoG K f.2 ((v, ((0 : XL K), piX x (XB K) B)) + Λ t) := by
    funext t
    rw [rho_term_eq K hL, zero_add, ← sliceT_apply]
    congr 1
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [Λ, x]
  have hD' : ContDiffAt ℝ d (rhoG K f.2) ((v, ((0 : XL K), piX x (XB K) B)) + Λ 0) := by
    rw [map_zero, add_zero]; exact hD
  refine ⟨?_, ?_⟩
  · rw [hf]
    exact ContDiffAt.comp (g := rhoG K f.2) (0 : Fin d → ℝ) hD' (contDiffAt_const.add Λ.contDiff.contDiffAt)
  unfold dirDeriv
  rw [hf, YMFlow.Lib.Taylor.iteratedFDeriv_comp_affine Λ hD', map_zero, add_zero]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply]
  unfold phR
  congr 1
  funext i
  have h1 : sliceT es Ys (Pi.single i 1) = atLink (es i) (Ys i) := by
    rw [sliceT_apply, Finset.sum_eq_single i (fun r' _ h' => by simp [h']) (by simp)]
    simp
  simp only [Λ, ContinuousLinearMap.comp_apply, h1, bT]
  rfl

end Torus

end YMFlow.Lib.Critical

end

-- from `YMFlow.M3.Proofs.FieldEnergyS.RhoV`
section

open Filter Topology
open scoped Classical

namespace YMFlow.Lib.Critical
open YMFlow.Lib.Taylor (XB rB)
open YMFlow.Lib.OneStep (piX)

variable {N : ℕ} {ε : ℝ}

/-! ## Cells -/

section Cells

variable {b : ℕ} {Lc Lf : ℕ+} (hL : (Lf : ℕ) = b * Lc)

theorem inCoarseT_cp (y : Pt (Torus Lc)) : InCoarseT b (coarsePt hL y) := fun α => by
  simp only [liftPt, YMFlow.Lib.Critical.val_coarsePt]; push_cast; exact dvd_mul_right _ _

theorem cellT_cp (y : Pt (Torus Lc)) : M2.cellT b Lc (coarsePt hL y) = y := YMFlow.Lib.Critical.cellBase_coarsePt hL y

theorem cp_cellT {x : Pt (Torus Lf)} (hx : InCoarseT b x) : coarsePt hL (M2.cellT b Lc x) = x := by
  have hb : 0 < b := Nat.pos_of_ne_zero fun h0 => by rw [h0, zero_mul] at hL; exact Lf.pos.ne' hL
  funext α
  have h1 : (x α).val < b * Lc := hL ▸ ZMod.val_lt (x α)
  have h2 : (x α).val / b < Lc := Nat.div_lt_of_lt_mul h1
  have h3 : b ∣ (x α).val := Int.natCast_dvd_natCast.1 (hx α)
  have h4 : (M2.cellT b Lc x α).val = (x α).val / b := ZMod.val_cast_of_lt h2
  show (((b * (M2.cellT b Lc x α).val : ℕ)) : ZMod (Lf : ℕ)) = x α
  rw [h4, Nat.mul_div_cancel' h3]
  exact ZMod.natCast_zmod_val _

/-- Sums over the coarse links as sums over the fine points of `bℤ⁴` and the directions. -/
theorem sum_coarse {b : ℕ} {Lc Lf : ℕ+} (hL : (Lf : ℕ) = b * Lc) (T : Link (Torus Lc) → ℝ) :
    ∑ f, T f = ∑ x : Pt (Torus Lf), ∑ i : Dir, if InCoarseT b x then T (M2.cellT b Lc x, i) else 0 := by
  have h1 : ∀ x : Pt (Torus Lf), (∑ i : Dir, if InCoarseT b x then T (M2.cellT b Lc x, i) else 0) =
      if InCoarseT b x then ∑ i, T (M2.cellT b Lc x, i) else 0 := fun x => by split_ifs <;> simp
  simp only [h1]
  rw [← Finset.sum_filter, Fintype.sum_prod_type]
  refine Finset.sum_nbij' (fun y => coarsePt hL y) (fun x => M2.cellT b Lc x) (fun y _ => by simp [inCoarseT_cp hL y])
    (fun _ _ => Finset.mem_univ _) (fun y _ => cellT_cp hL y) (fun x hx => cp_cellT hL (Finset.mem_filter.1 hx).2) fun y _ => ?_
  rw [cellT_cp hL]

end Cells

theorem cellT_pr {b : ℕ} {Lc Lf : ℕ+} (hL : (Lf : ℕ) = b * Lc) (x : Pt ℤ) :
    M2.cellT b Lc (proj Lf x) = proj Lc (M2.cellZ b x) := by
  have hb : 0 < b := Nat.pos_of_ne_zero fun h0 => by rw [h0, zero_mul] at hL; exact Lf.pos.ne' hL
  funext α
  show ((((proj Lf x α).val / b : ℕ)) : ZMod (Lc : ℕ)) = ((x α / (b : ℤ) : ℤ) : ZMod (Lc : ℕ))
  have h1 : (((proj Lf x α).val : ℕ) : ℤ) = x α % ((Lf : ℕ) : ℤ) := ZMod.val_intCast _
  have h2 : (((proj Lf x α).val / b : ℕ) : ℤ) = x α % ((Lf : ℕ) : ℤ) / b := by rw [Int.natCast_div, h1]
  rw [← Int.cast_natCast, h2, ZMod.intCast_eq_intCast_iff_dvd_sub]
  have hb' : (b : ℤ) ≠ 0 := by exact_mod_cast hb.ne'
  refine ⟨x α / ((Lf : ℕ) : ℤ), ?_⟩
  have e : x α = x α % ((Lf : ℕ) : ℤ) + b * ((Lc : ℕ) * (x α / ((Lf : ℕ) : ℤ))) := by
    have h3 := Int.emod_add_mul_ediv (x α) ((Lf : ℕ) : ℤ)
    have h4 : ((Lf : ℕ) : ℤ) = b * (Lc : ℕ) := by exact_mod_cast hL
    rw [← mul_assoc, ← h4]; exact h3.symm
  have h5 : x α / (b : ℤ) = x α % ((Lf : ℕ) : ℤ) / b + (Lc : ℕ) * (x α / ((Lf : ℕ) : ℤ)) := by
    conv_lhs => rw [e]
    exact Int.add_mul_ediv_left _ _ hb'
  rw [h5]; ring

/-! ## Coefficients of paths -/

section Jets

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem chJ_congr_jet (φ : E → ℝ) {p p' : ℕ → E} (h1 : p 1 = p' 1) (h2 : p 2 = p' 2) (n : ℕ) : chJ φ p n = chJ φ p' n := by
  match n with
  | 0 => rfl
  | 1 => simp only [chJ, h1]
  | 2 => simp only [chJ, h1, h2]
  | _ + 3 => rfl

theorem jetV_hasDeriv {γ : ℝ → E} (hγ : ContDiffAt ℝ 2 γ 0) :
    (∀ᶠ s in 𝓝 (0 : ℝ), HasDerivAt γ (deriv γ s) s) ∧ HasDerivAt (deriv γ) (deriv (deriv γ) 0) 0 := by
  refine ⟨(hγ.eventually (by norm_num)).mono fun s hs => (hs.differentiableAt (by norm_num)).hasDerivAt, ?_⟩
  have : ContDiffAt ℝ 1 (deriv γ) 0 := (hγ.fderiv_right (m := 1) (by norm_num)).clm_apply (contDiffAt_const (c := (1 : ℝ)))
  exact (this.differentiableAt (by norm_num)).hasDerivAt

/-- The coefficients of a linear image of two paths. -/
theorem jetV_map {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] {γ : ℝ → E} {η : ℝ → F} (hγ : ContDiffAt ℝ 2 γ 0)
    (hη : ContDiffAt ℝ 2 η 0) (Λ : E →L[ℝ] G) (Λ' : F →L[ℝ] G) {j : ℕ} (hj : j ≤ 2) :
    jetV (fun s => Λ (γ s) + Λ' (η s)) j = Λ (jetV γ j) + Λ' (jetV η j) := by
  obtain ⟨a1, a2⟩ := jetV_hasDeriv hγ
  obtain ⟨b1, b2⟩ := jetV_hasDeriv hη
  have h1 : deriv (fun s => Λ (γ s) + Λ' (η s)) =ᶠ[𝓝 0] fun s => Λ (deriv γ s) + Λ' (deriv η s) := by
    filter_upwards [a1, b1] with s ha hb
    exact ((Λ.hasFDerivAt.comp_hasDerivAt s ha).add (Λ'.hasFDerivAt.comp_hasDerivAt s hb)).deriv
  interval_cases j
  · rfl
  · exact h1.eq_of_nhds
  · have h2 : HasDerivAt (fun s => Λ (deriv γ s) + Λ' (deriv η s)) (Λ (deriv (deriv γ) 0) + Λ' (deriv (deriv η) 0)) 0 :=
      (Λ.hasFDerivAt.comp_hasDerivAt (0 : ℝ) a2).add (Λ'.hasFDerivAt.comp_hasDerivAt (0 : ℝ) b2)
    simp only [jetV]
    rw [h1.deriv_eq, h2.deriv, smul_add, map_smul, map_smul]

end Jets

/-! ## The vertex -/

section Vertex

variable (K : Construction N ε) {Lc Lf : ℕ+}

/-- The coarse part of `Φ(U, exp(C))`. -/
def rhoF (C : Field (Torus Lc) (Lie N)) (U : Field (Torus Lf) (SU N)) : ℝ := ∑ f, rho (expSU (C f) * (K.qLocal U f)⁻¹)

/-- The coefficient of one coarse term. -/
def rJ (Lc : ℕ+) (q : ℕ → Field (Torus Lc) (Lie N)) (p : ℕ → Field (Torus Lf) (Lie N)) (n : ℕ) {d : ℕ}
    (is : Fin d → FLabT Lf N) (x : Pt (Torus Lf)) (i : Dir) : ℝ :=
  if InCoarseT K.b x then chJ (phR K i (bT x (XB K) (lk is) (bs is)))
    (fun j => (q j (M2.cellT K.b Lc x, i), piX x (XB K) (p j))) n else 0

/-- The properties of the constants of the coarse terms (`rho_consts`). -/
def RTB (d : ℕ) (δ C : ℝ) : Prop :=
  ∀ (i : Dir) (x : Lie N × XL K), ‖x‖ < δ → ContDiffAt ℝ d (rhoG K i) (x.1, (0, x.2)) ∧
    ∀ (β : Fin d → XL K × XL K) (j : ℕ), j ≤ 2 → ContDiffAt ℝ j (phR K i β) x ∧
      ‖iteratedFDeriv ℝ j (phR K i β) x‖ ≤ C * ∏ r, ‖β r‖

variable {K}

/-- **The coefficients of the coarse part of a vertex along paths.** -/
theorem rho_vertex (hL : (Lf : ℕ) = K.b * Lc) {d : ℕ} {δ C : ℝ} (hδ : 0 < δ) (hR : RTB K d δ C)
    {γ : ℝ → Field (Torus Lf) (Lie N)} {η : ℝ → Field (Torus Lc) (Lie N)} (hγ : ContDiffAt ℝ 2 γ 0) (h0 : γ 0 = 0)
    (hη : ContDiffAt ℝ 2 η 0) (h0' : η 0 = 0) (is : Fin d → FLabT Lf N) {n : ℕ} (hn : n ≤ 2) :
    ContDiffAt ℝ 2 (fun s => dirDeriv (fun A => rhoF K (η s) (expMul A (expField (γ s)))) 0 (lk is) (bs is)) 0 ∧
      taylorCoeff n (fun s => dirDeriv (fun A => rhoF K (η s) (expMul A (expField (γ s)))) 0 (lk is) (bs is)) =
        ∑ x, ∑' i, rJ K Lc (jetV η) (jetV γ) n is x i := by
  set g : Link (Torus Lc) → ℝ → Lie N × XL K := fun f s => (η s f, piX (coarsePt hL f.1) (XB K) (γ s))
  set φ : Link (Torus Lc) → Lie N × XL K → ℝ := fun f => phR K f.2 (bT (coarsePt hL f.1) (XB K) (lk is) (bs is))
  have hgs : ∀ f, ContDiffAt ℝ 2 (g f) 0 := fun f =>
    (contDiffAt_pi.1 hη f).prodMk ((piX (coarsePt hL f.1) (XB K)).contDiff.contDiffAt.comp (0 : ℝ) hγ)
  have hg0 : ∀ f, g f 0 = 0 := fun f => by simp only [g, h0, h0', map_zero, Pi.zero_apply]; rfl
  have hφ : ∀ f, ContDiffAt ℝ 2 (φ f) 0 := fun f => ((hR f.2 0 (by simpa using hδ)).2 _ 2 le_rfl).1
  have hev : (fun s => dirDeriv (fun A => rhoF K (η s) (expMul A (expField (γ s)))) 0 (lk is) (bs is)) =ᶠ[𝓝 0]
      fun s => ∑ f, φ f (g f s) := by
    have hsm : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ f, ‖g f s‖ < δ := eventually_all.2 fun f => by
      have h1 := (hgs f).continuousAt.norm
      exact h1.eventually (gt_mem_nhds (show ‖g f 0‖ < δ by rw [hg0, norm_zero]; exact hδ))
    filter_upwards [hsm] with s hs
    have h2 := fun f => rho_term_dir K hL (γ s) (η s f) f (lk is) (bs is) (hR f.2 _ (hs f)).1
    unfold dirDeriv rhoF
    rw [iteratedFDeriv_fun_sum_apply fun f _ => (h2 f).1, _root_.sum_apply]
    exact Finset.sum_congr rfl fun f _ => (h2 f).2
  have hsm : ∀ f, ContDiffAt ℝ 2 (fun s => φ f (g f s)) 0 := fun f =>
    ContDiffAt.comp (g := φ f) (0 : ℝ) (by rw [hg0]; exact hφ f) (hgs f)
  refine ⟨(ContDiffAt.sum fun f _ => hsm f).congr_of_eventuallyEq hev, ?_⟩
  rw [YMFlow.Lib.Misc.taylorCoeff_congr hev n,
    YMFlow.Lib.Taylor.taylorCoeff_sum_Output _ _ _ fun f _ => (hsm f).of_le (by exact_mod_cast hn), sum_coarse hL]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [tsum_fintype]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold rJ
  split_ifs with hx
  swap
  · rfl
  rw [tc_chJ (hφ _) (hgs _) (hg0 _) hn]
  have e : φ (M2.cellT K.b Lc x, i) = phR K i (bT x (XB K) (lk is) (bs is)) := by simp only [φ, cp_cellT hL hx]
  have hj : ∀ j ≤ 2, jetV (g (M2.cellT K.b Lc x, i)) j =
      (jetV η j (M2.cellT K.b Lc x, i), piX x (XB K) (jetV γ j)) := fun j hj => by
    have h1 := jetV_map hη hγ ((ContinuousLinearMap.inl ℝ (Lie N) (XL K)).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Link (Torus Lc) => Lie N) (M2.cellT K.b Lc x, i)))
      ((ContinuousLinearMap.inr ℝ (Lie N) (XL K)).comp (piX x (XB K))) hj
    have h2 : g (M2.cellT K.b Lc x, i) = fun s => ((ContinuousLinearMap.inl ℝ (Lie N) (XL K)).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Link (Torus Lc) => Lie N) (M2.cellT K.b Lc x, i))) (η s) +
        ((ContinuousLinearMap.inr ℝ (Lie N) (XL K)).comp (piX x (XB K))) (γ s) := by
      funext s; simp [g, cp_cellT hL hx]
    rw [h2, h1]; simp
  rw [e]
  exact chJ_congr_jet _ (hj 1 (by norm_num)) (hj 2 le_rfl) n

end Vertex

end YMFlow.Lib.Critical

end

-- from `YMFlow.M3.Proofs.FieldEnergyS.RhoL`
section

open Filter Topology
open scoped Classical

namespace YMFlow.Lib.Critical
open YMFlow.Lib.Taylor (XB rB)
open YMFlow.Lib.OneStep (piX)

variable {N : ℕ} {ε : ℝ} {K : Construction N ε} {Lc Lf : ℕ → ℕ+} {d : ℕ}

/-- The weight of the coarse terms (a constant). -/
def rW (K : Construction N ε) (μ κ : ℝ) (d : ℕ) (_ : Dir) : ℝ := Real.exp ((μ + κ * d) * dOrigin (XB K))

theorem jetV_coarse_le {L : ℕ+} {η : ℝ → Field (Torus L) (Lie N)} (hη : ContDiffAt ℝ 2 η 0) {D t : ℝ}
    (h : ∀ n ≤ 2, ∀ ℓ : FLabT L N, |crdJ η n ℓ| ≤ D * Real.exp (t * (pdist ℓ.1.1 0 : ℝ))) (f : Link (Torus L)) {j : ℕ}
    (hj : j ≤ 2) (hj' : 1 ≤ j) :
    ‖jetV η j f‖ ≤ Fintype.card (LieIdx N) * (D * Real.exp (t * (pdist f.1 0 : ℝ))) :=
  norm_le_crd _ fun α => by rw [crd_jetV hη hj hj' (f, α)]; exact h j hj (f, α)

/-- **The bounds of the coarse terms along paths.** -/
theorem rJ_star (hLc : Tendsto (fun m => (Lc m : ℕ)) atTop atTop) (hLf : Tendsto (fun m => (Lf m : ℕ)) atTop atTop)
    (hcp : ∀ m, (Lf m : ℕ) = K.b * Lc m) {δ C : ℝ} (hδ : 0 < δ) (hC : 0 ≤ C) (hR : RTB K d δ C)
    {γ : ∀ m, ℝ → Field (Torus (Lf m)) (Lie N)} {η : ∀ m, ℝ → Field (Torus (Lc m)) (Lie N)}
    (hγ : ∀ᶠ m in atTop, ContDiffAt ℝ 2 (γ m) 0) (hη : ∀ᶠ m in atTop, ContDiffAt ℝ 2 (η m) 0) {θ M μ κ : ℝ}
    (hθ : 0 ≤ θ) (hM : 0 ≤ M) (hu : UDec (fSys N hLf) θ M fun m => crdJ (γ m))
    (hv : UDec (fSys N hLc) θ M fun m => crdJ (η m)) (hμ : 2 * (M * θ) ≤ μ) (hκ : 0 ≤ κ) {n : ℕ} (hn : n ≤ 2) :
    StarB μ κ (rW K μ κ d) fun m (is : Fin d → FLabT (Lf m) N) x i =>
      rJ K (Lc m) (jetV (η m)) (jetV (γ m)) n is x i := by
  obtain ⟨D, hD, hu⟩ := hu
  obtain ⟨D', hD', hv⟩ := hv
  set k : ℝ := (Fintype.card (LieIdx N) : ℝ)
  set E : ℝ := k * (D + D')
  have hk : 0 ≤ k := Nat.cast_nonneg _
  have hE : 0 ≤ E := by positivity
  have ht : 0 ≤ M * θ := mul_nonneg hM hθ
  refine ⟨2 * C * (1 + E) ^ 2, by positivity, ?_⟩
  filter_upwards [hγ, hη, hu, hv] with m hγ hη hu hv is x i
  have hpos : 0 ≤ 2 * C * (1 + E) ^ 2 * rW K μ κ d i *
      (Real.exp (μ * (pdist x 0 : ℝ)) * Real.exp (-(κ * cdT x is))) := by
    unfold rW; positivity
  unfold rJ
  split_ifs with hx
  swap
  · rw [abs_zero]; exact hpos
  have hB := fun j (hj : j ≤ 2) => ((hR i 0 (by simpa using hδ)).2 (bT x (XB K) (lk is) (bs is)) j hj).2
  by_cases hh : ∀ r, ∃ l ∈ XB K, projLink (Lf m) (l.1 + liftPt x, l.2) = lk is r
  · have hB' : ∀ j ≤ 2, ‖iteratedFDeriv ℝ j (phR K i (bT x (XB K) (lk is) (bs is))) 0‖ ≤ C * 1 := fun j hj =>
      (hB j hj).trans (mul_le_mul_of_nonneg_left (prod_bT_le x (XB K) is) hC)
    have hp : ∀ j ≤ 2, 1 ≤ j → ‖((jetV (η m) j (M2.cellT K.b (Lc m) x, i), piX x (XB K) (jetV (γ m) j)) : Lie N × XL K)‖ ≤
        E * Real.exp (M * θ * ((pdist x 0 : ℝ) + dOrigin (XB K))) := fun j hj hj' => by
      set e := Real.exp (M * θ * ((pdist x 0 : ℝ) + dOrigin (XB K)))
      have he : 0 ≤ e := (Real.exp_pos _).le
      have h1 : ‖piX x (XB K) (jetV (γ m) j)‖ ≤ k * D * e := norm_piX_jet hγ hD ht hu x (XB K) hj hj'
      have h2 := jetV_coarse_le hη hv (M2.cellT K.b (Lc m) x, i) hj hj'
      have h3 : Real.exp (M * θ * (pdist (M2.cellT K.b (Lc m) x) 0 : ℝ)) ≤ e := by
        refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ ht)
        have h4 := YMFlow.Lib.LatticeSym.pdist_cellT_le (hcp m) x 0
        rw [cellT_zero] at h4
        have h5 : (pdist (M2.cellT K.b (Lc m) x) 0 : ℝ) ≤ pdist x 0 := by exact_mod_cast h4
        have h6 : (0 : ℝ) ≤ dOrigin (XB K) := Nat.cast_nonneg _
        linarith
      have h7 : k * (D' * Real.exp (M * θ * (pdist (M2.cellT K.b (Lc m) x) 0 : ℝ))) ≤ k * D' * e := by
        rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left h3 (by positivity)
      have a1 : 0 ≤ k * D * e := by positivity
      have a2 : 0 ≤ k * D' * e := by positivity
      have e1 : E * e = k * D * e + k * D' * e := by simp only [E]; ring
      rw [e1]
      exact norm_prod_le_iff.2 ⟨(h2.trans h7).trans (by linarith), h1.trans (by linarith)⟩
    refine (abs_chJ_le hB' (by positivity) hp hn).trans ?_
    refine wJ_arith hC zero_le_one hE ht (Nat.cast_nonneg _) (Nat.cast_nonneg _) hμ hκ ?_ (by rw [one_mul]; exact le_rfl)
    unfold cdT
    refine (Finset.sum_le_card_nsmul _ _ (dOrigin (XB K) : ℝ) fun r _ => ?_).trans (by simp)
    obtain ⟨l, hl, he⟩ := hh r
    have h1 := pdist_tau_center l.1 x
    have h2 := YMFlow.Lib.Taylor.pdist_le_dOrigin hl
    have h3 : (is r).1.1 = proj (Lf m) (l.1 + liftPt x) := (congrArg Prod.fst he).symm
    rw [h3]
    exact_mod_cast h1.trans h2
  · push Not at hh
    obtain ⟨r, hr⟩ := hh
    rw [chJ_eq_zero _ hn fun j hj => ?_, abs_zero]
    · exact hpos
    · have h2 : ∏ i, ‖bT x (XB K) (lk is) (bs is) i‖ = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ r) (by rw [bT_eq_zero x (XB K) _ _ r hr, norm_zero])
      have h1 := hB j hj
      rwa [h2, mul_zero] at h1

/-- The limit of a coarse term. -/
def rZ (K : Construction N ε) (v u : ℕ → FLab N → ℝ) (n : ℕ) (is : Fin d → FLab N) (x : Pt ℤ) (i : Dir) : ℝ :=
  if InCoarseZ K.b x then chJ (phR K i (βd (XB K) x (lk is) (bs is)))
    (fun j => (pZ v j (M2.cellZ K.b x, i), rB (XB K) x (pZ u j))) n else 0

/-- **The limits of the coarse terms.** -/
theorem rJ_tendsto (hLc : Tendsto (fun m => (Lc m : ℕ)) atTop atTop) (hLf : Tendsto (fun m => (Lf m : ℕ)) atTop atTop)
    (hcp : ∀ m, (Lf m : ℕ) = K.b * Lc m)
    {γ : ∀ m, ℝ → Field (Torus (Lf m)) (Lie N)} {η : ∀ m, ℝ → Field (Torus (Lc m)) (Lie N)}
    (hγ : ∀ᶠ m in atTop, ContDiffAt ℝ 2 (γ m) 0) (hη : ∀ᶠ m in atTop, ContDiffAt ℝ 2 (η m) 0) {u v : ℕ → FLab N → ℝ}
    (hu : UCvg (fSys N hLf) (fun m => crdJ (γ m)) u) (hv : UCvg (fSys N hLc) (fun m => crdJ (η m)) v) {n : ℕ}
    (hn : n ≤ 2) (is : Fin d → FLab N) (x : Pt ℤ) (i : Dir) :
    Tendsto (fun m => rJ K (Lc m) (jetV (η m)) (jetV (γ m)) n (fun r => (fSys N hLf).pr m (is r)) (proj (Lf m) x) i) atTop
      (𝓝 (rZ K v u n is x i)) := by
  have hχ : ∀ m, InCoarseT K.b (proj (Lf m) x) ↔ InCoarseZ K.b x := fun m => inCoarseT_proj ⟨Lc m, hcp m⟩ x
  by_cases h : InCoarseZ K.b x
  swap
  · unfold rZ rJ
    simp only [hχ, if_neg h]
    exact tendsto_const_nhds
  have hcl : ∀ j ≤ 2, 1 ≤ j → Tendsto (fun m => jetV (η m) j (M2.cellT K.b (Lc m) (proj (Lf m) x), i)) atTop
      (𝓝 (pZ v j (M2.cellZ K.b x, i))) := fun j hj hj' => by
    have h1 : Tendsto (fun m => ∑ α, crdJ (η m) j ((fSys N hLc).pr m ((M2.cellZ K.b x, i), α)) • lieBasis N α) atTop
        (𝓝 (∑ α, v j ((M2.cellZ K.b x, i), α) • lieBasis N α)) :=
      tendsto_finsetSum _ fun α _ => (hv j hj _).smul_const _
    refine h1.congr' ?_
    filter_upwards [hη] with m hm
    rw [cellT_pr (hcp m), ← (lieBasis N).sum_repr' (jetV (η m) j (proj (Lc m) (M2.cellZ K.b x), i))]
    exact Finset.sum_congr rfl fun α _ =>
      congrArg (· • lieBasis N α) (crd_jetV hm hj hj' ((proj (Lc m) (M2.cellZ K.b x), i), α)).symm
  have h1 := chJ_tendsto (phR K i (βd (XB K) x (lk is) (bs is)))
    (fun j hj hj' => (hcl j hj hj').prodMk_nhds (piX_tendsto hLf hγ hu x (XB K) hj hj')) hn
  unfold rZ
  rw [if_pos h]
  refine h1.congr' ?_
  filter_upwards [bT_ev hLf is x (XB K)] with m hb
  unfold rJ
  rw [if_pos ((hχ m).2 h), hb]

end YMFlow.Lib.Critical

end

-- from `YMFlow.M3.Proofs.FieldEnergyS.VData`
section

open Filter Topology
open scoped Classical

namespace YMFlow.Lib.Critical
open YMFlow.Lib.Taylor (XB)

variable {N : ℕ} {L : ℕ → ℕ+} {d : ℕ}

/-- **The vertices along paths.** -/
structure VGood (hL : Tendsto (fun m => (L m : ℕ)) atTop atTop) (μ κ : ℝ)
    (V : ∀ m, ℝ → (Fin d → FLabT (L m) N) → ℝ) (VZ : ℕ → (Fin d → FLab N) → ℝ) : Prop where
  smooth : ∀ᶠ m in atTop, ∀ is, ContDiffAt ℝ 2 (fun s => V m s is) 0
  vb : ∀ n ≤ 2, VBT μ κ fun m is => taylorCoeff n fun s => V m s is
  lim : ∀ n ≤ 2, ∀ is : Fin d → FLab N, Tendsto (fun m => taylorCoeff n fun s => V m s fun r => (fSys N hL).pr m (is r))
    atTop (𝓝 (VZ n is))

theorem tc_add {f g : ℝ → ℝ} (hf : ContDiffAt ℝ 2 f 0) (hg : ContDiffAt ℝ 2 g 0) {n : ℕ} (hn : n ≤ 2) :
    taylorCoeff n (fun s => f s + g s) = taylorCoeff n f + taylorCoeff n g := by
  unfold taylorCoeff
  rw [iteratedDeriv_fun_add (hf.of_le (by exact_mod_cast hn)) (hg.of_le (by exact_mod_cast hn)), add_div]

section Rules

variable {hL : Tendsto (fun m => (L m : ℕ)) atTop atTop} {μ μ' κ κ' : ℝ}
  {V V' : ∀ m, ℝ → (Fin d → FLabT (L m) N) → ℝ} {VZ VZ' : ℕ → (Fin d → FLab N) → ℝ}

theorem VGood.congr (h : VGood hL μ κ V VZ) (he : ∀ᶠ m in atTop, ∀ is, (fun s => V' m s is) =ᶠ[𝓝 0] fun s => V m s is) :
    VGood hL μ κ V' VZ where
  smooth := by filter_upwards [h.smooth, he] with m hm hm' is; exact (hm is).congr_of_eventuallyEq (hm' is)
  vb n hn := by
    obtain ⟨C, hC, hb⟩ := h.vb n hn
    refine ⟨C, hC, ?_⟩
    filter_upwards [hb, he] with m hm hm' is
    rw [YMFlow.Lib.Misc.taylorCoeff_congr (hm' is) n]; exact hm is
  lim n hn is := by
    refine (h.lim n hn is).congr' ?_
    filter_upwards [he] with m hm
    exact (YMFlow.Lib.Misc.taylorCoeff_congr (hm _) n).symm

theorem VGood.add (h : VGood hL μ κ V VZ) (h' : VGood hL μ κ V' VZ') :
    VGood hL μ κ (fun m s is => V m s is + V' m s is) fun n is => VZ n is + VZ' n is where
  smooth := by filter_upwards [h.smooth, h'.smooth] with m hm hm' is; exact (hm is).add (hm' is)
  vb n hn := by
    obtain ⟨C, hC, hb⟩ := h.vb n hn
    obtain ⟨C', hC', hb'⟩ := h'.vb n hn
    refine ⟨C + C', add_nonneg hC hC', ?_⟩
    filter_upwards [hb, hb', h.smooth, h'.smooth] with m a1 a2 a3 a4 is
    rw [tc_add (a3 is) (a4 is) hn]
    refine (abs_add_le _ _).trans ((add_le_add (a1 is) (a2 is)).trans (le_of_eq (by ring)))
  lim n hn is := by
    refine ((h.lim n hn is).add (h'.lim n hn is)).congr' ?_
    filter_upwards [h.smooth, h'.smooth] with m a3 a4
    exact (tc_add (a3 _) (a4 _) hn).symm

end Rules

/-! ## The actions -/

section Action

variable {c : ℝ} {Cj : ℕ → ℝ}

theorem onX_true (W : LocalTerms N c Cj) {L : ℕ+} (U : Field (Torus L) (SU N)) : onX W (fun _ => True) U = W.onTorus U := by
  unfold onX; simp only [if_true]; rfl

/-- **The vertices of the sums of local terms over a set of points.** -/
theorem onX_good (W : LocalTerms N c Cj) {hL : Tendsto (fun m => (L m : ℕ)) atTop atTop} (hd : 0 < d)
    (χ : ∀ m, Pt (Torus (L m)) → Prop) {χZ : Pt ℤ → Prop} (hχ : ∀ x, ∀ᶠ m in atTop, (χ m (proj (L m) x) ↔ χZ x))
    {θ M μ κ : ℝ} {γ : ∀ m, ℝ → Field (Torus (L m)) (Lie N)} {u : ℕ → FLab N → ℝ} (p : FPath hL θ M γ u) (hθ : 0 ≤ θ)
    (hM : 0 ≤ M) (hμ : 2 * (M * θ) ≤ μ) (hκ : 4 * μ < κ) (hc : μ + κ * d ≤ c / 2) :
    VGood (d := d) hL μ (κ / (4 * d))
      (fun m s is => dirDeriv (fun A => onX W (χ m) (expMul A (expField (γ m s)))) 0 (lk is) (bs is))
      fun n is => ∑' q : Pt ℤ × Finset (Link ℤ), wZ W χZ u n is q.1 q.2 := by
  obtain ⟨δ, C, hδ, hC, hW, hJ⟩ := act_consts (N := N) (c := c) (Cj := Cj) d
  have hμ0 : 0 ≤ μ := le_trans (by positivity) hμ
  have hκ0 : 0 ≤ κ := by linarith
  have hst := fun n (hn : n ≤ 2) => wJ_star (d := d) hL hδ hC (hW W) χ p.smooth hθ hM p.dec hμ hκ0 hc hn
  have hsum := summable_hW W (4 * (d + 2)) (d + 2)
  have h0 := hWg_nonneg W (4 * (d + 2)) (d + 2)
  have he : ∀ᶠ m in atTop, ∀ n ≤ 2, ∀ is : Fin d → FLabT (L m) N,
      taylorCoeff n (fun s => dirDeriv (fun A => onX W (χ m) (expMul A (expField (γ m s)))) 0 (lk is) (bs is)) =
        starV (fun m (is : Fin d → FLabT (L m) N) x S => wJ W (χ m) (jetV (γ m)) n is x S) m is := by
    filter_upwards [p.smooth, p.zero] with m h1 h2 n hn is
    exact (onX_vertex hδ hC (hW W) hJ (χ m) h1 h2 is hn).2
  refine ⟨?_, fun n hn => ?_, fun n hn is => ?_⟩
  · filter_upwards [p.smooth, p.zero] with m h1 h2 is
    have h3 := (onX_vertex hδ hC (hW W) hJ (χ m) h1 h2 is (le_refl 2)).1
    exact ContDiffAt.comp (g := fun B : Field (Torus (L m)) (Lie N) =>
      dirDeriv (fun A => onX W (χ m) (expMul A (expField B))) 0 (lk is) (bs is)) (0 : ℝ) (by rw [h2]; exact h3) h1
  · obtain ⟨E, hE, hb⟩ := (hst n hn).vb hL hd hsum h0 hμ0 hκ
    refine ⟨E, hE, ?_⟩
    filter_upwards [hb, he] with m h1 h2 is
    rw [h2 n hn is]; exact h1 is
  · refine ((hst n hn).tendsto hL hd hsum h0 hμ0 hκ is
      fun x S => wJ_tendsto hL W hχ p.smooth p.cvg hn is x S).congr' ?_
    filter_upwards [he] with m h2
    exact (h2 n hn _).symm

/-- **The vertices of an action.** -/
theorem act_good (W : LocalTerms N c Cj) {hL : Tendsto (fun m => (L m : ℕ)) atTop atTop} (hd : 0 < d)
    {θ M μ κ : ℝ} {γ : ∀ m, ℝ → Field (Torus (L m)) (Lie N)} {u : ℕ → FLab N → ℝ} (p : FPath hL θ M γ u) (hθ : 0 ≤ θ)
    (hM : 0 ≤ M) (hμ : 2 * (M * θ) ≤ μ) (hκ : 4 * μ < κ) (hc : μ + κ * d ≤ c / 2) :
    VGood (d := d) hL μ (κ / (4 * d))
      (fun m s is => dirDeriv (fun A => W.onTorus (expMul A (expField (γ m s)))) 0 (lk is) (bs is))
      fun n is => ∑' q : Pt ℤ × Finset (Link ℤ), wZ W (fun _ => True) u n is q.1 q.2 := by
  have h := onX_good W hd (fun _ _ => True) (χZ := fun _ => True) (fun _ => Eventually.of_forall fun _ => Iff.rfl)
    p hθ hM hμ hκ hc
  simpa only [onX_true] using h

/-- The action along a slice is smooth. -/
theorem onTorus_slice (W : LocalTerms N c Cj) {L : ℕ+} (U : Field (Torus L) (SU N)) (es : Fin d → Link (Torus L))
    (Ys : Fin d → Lie N) :
    ContDiffAt ℝ d (fun t : Fin d → ℝ => W.onTorus (expMul (0 + ∑ r, t r • atLink (es r) (Ys r)) U)) 0 := by
  set ι := (YMFlow.Lib.Misc.iotaU (N := N) L).comp (sliceT es Ys)
  have h1 : ContDiffAt ℝ d (chart (torusSum (L := L) W.a) (YMFlow.Lib.Torus.UL L) U) (ι 0) := by
    rw [map_zero]; exact ContDiffAt.of_le (YMFlow.Lib.Torus.isCk_torusSum W U) (by exact_mod_cast le_top)
  have h2 := h1.comp (0 : Fin d → ℝ) ι.contDiff.contDiffAt
  refine h2.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
  show W.onTorus _ = W.onTorus (expMul (extendZero (YMFlow.Lib.Torus.UL L) (ι t)) U)
  congr 2
  rw [zero_add, ← sliceT_apply]
  funext e
  simp [extendZero, ι, YMFlow.Lib.Misc.iotaU]

end Action

/-! ## The vertices of `Φ` -/

section Phi

variable {ε c : ℝ} {Cj : ℕ → ℝ} {K : Construction N ε} {Lc : ℕ → ℕ+}

/-- The coarse part along a slice is smooth at small fields. -/
theorem rhoF_slice {Lc Lf : ℕ+} (hL : (Lf : ℕ) = K.b * Lc) {δ C : ℝ} (hδ : 0 < δ) (hR : RTB K d δ C)
    {γ : ℝ → Field (Torus Lf) (Lie N)} {η : ℝ → Field (Torus Lc) (Lie N)} (hγ : ContDiffAt ℝ 2 γ 0) (h0 : γ 0 = 0)
    (hη : ContDiffAt ℝ 2 η 0) (h0' : η 0 = 0) : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ (es : Fin d → Link (Torus Lf)) (Ys : Fin d → Lie N),
      ContDiffAt ℝ d (fun t : Fin d → ℝ => rhoF K (η s) (expMul (0 + ∑ r, t r • atLink (es r) (Ys r)) (expField (γ s)))) 0 := by
  have h1 : ∀ᶠ s in 𝓝 (0 : ℝ), ‖(η s, γ s)‖ < δ := by
    have h2 := (hη.continuousAt.prodMk hγ.continuousAt).norm
    exact h2.eventually (gt_mem_nhds (show ‖(η 0, γ 0)‖ < δ by rw [h0, h0']; simpa using hδ))
  filter_upwards [h1] with s hs es Ys
  refine ContDiffAt.sum fun f _ => (rho_term_dir K hL (γ s) (η s f) f es Ys (hR f.2 (_, _) ?_).1).1
  refine lt_of_le_of_lt (norm_prod_le_iff.2 ⟨?_, ?_⟩) hs
  · exact (norm_le_pi_norm (η s) f).trans (norm_fst_le (η s, γ s))
  · exact (YMFlow.Lib.OneStep.norm_piX_apply_le _ _ _).trans (norm_snd_le (η s, γ s))

/-- The limit of the coefficients of the vertices of `Φ`. -/
def phiZ (K : Construction N ε) (W0 : LocalAction N c Cj) (v u : ℕ → FLab N → ℝ) (n : ℕ) (is : Fin d → FLab N) : ℝ :=
  (∑' q : Pt ℤ × Finset (Link ℤ), wZ W0.toLocalTerms (fun _ => True) u n is q.1 q.2) +
    ∑' q : Pt ℤ × Dir, rZ K v u n is q.1 q.2

/-- **The vertices of `Φ`.** -/
theorem phi_good (H : HaarChart N) (W0 : LocalAction N c Cj) {hLc : Tendsto (fun m => (Lc m : ℕ)) atTop atTop}
    {hLf : Tendsto (fun m => (L m : ℕ)) atTop atTop} (hcp : ∀ m, (L m : ℕ) = K.b * Lc m) (hd : 0 < d)
    {θ M μ κ : ℝ} {γ : ∀ m, ℝ → Field (Torus (L m)) (Lie N)} {u : ℕ → FLab N → ℝ} (p : FPath hLf θ M γ u)
    {η : ∀ m, ℝ → Field (Torus (Lc m)) (Lie N)} {v : ℕ → FLab N → ℝ} (q : FPath hLc θ M η v) (hθ : 0 ≤ θ)
    (hM : 0 ≤ M) (hμ : 2 * (M * θ) ≤ μ) (hκ : 4 * μ < κ) (hc : μ + κ * d ≤ c / 2) :
    VGood (d := d) hLf μ (κ / (4 * d)) (fun m s is => dirDeriv (fun A => torusPhi K W0 (expMul A (expField (γ m s)))
      (expField (η m s))) 0 (lk is) (bs is)) (phiZ K W0 v u) := by
  obtain ⟨δ, C, hδ, hC, hR⟩ := rho_consts H K d
  have hμ0 : 0 ≤ μ := le_trans (by positivity) hμ
  have hκ0 : 0 ≤ κ := by linarith
  have hst := fun n (hn : n ≤ 2) => rJ_star (K := K) (d := d) hLc hLf hcp hδ hC hR p.smooth q.smooth hθ hM p.dec q.dec hμ hκ0 hn
  have hsum : Summable (rW K μ κ d) := Summable.of_finite
  have h0 : ∀ i, 0 ≤ rW K μ κ d i := fun _ => (Real.exp_pos _).le
  have he : ∀ᶠ m in atTop, ∀ n ≤ 2, ∀ is : Fin d → FLabT (L m) N,
      taylorCoeff n (fun s => dirDeriv (fun A => rhoF K (η m s) (expMul A (expField (γ m s)))) 0 (lk is) (bs is)) =
        starV (fun m (is : Fin d → FLabT (L m) N) x i => rJ K (Lc m) (jetV (η m)) (jetV (γ m)) n is x i) m is := by
    filter_upwards [p.smooth, p.zero, q.smooth, q.zero] with m h1 h2 h3 h4 n hn is
    exact (rho_vertex (hcp m) hδ hR h1 h2 h3 h4 is hn).2
  have hρ : VGood (d := d) hLf μ (κ / (4 * d))
      (fun m s is => dirDeriv (fun A => rhoF K (η m s) (expMul A (expField (γ m s)))) 0 (lk is) (bs is))
      fun n is => ∑' q : Pt ℤ × Dir, rZ K v u n is q.1 q.2 := by
    refine ⟨?_, fun n hn => ?_, fun n hn is => ?_⟩
    · filter_upwards [p.smooth, p.zero, q.smooth, q.zero] with m h1 h2 h3 h4 is
      exact (rho_vertex (hcp m) hδ hR h1 h2 h3 h4 is (le_refl 2)).1
    · obtain ⟨E, hE, hb⟩ := (hst n hn).vb hLf hd hsum h0 hμ0 hκ
      refine ⟨E, hE, ?_⟩
      filter_upwards [hb, he] with m h1 h2 is
      rw [h2 n hn is]; exact h1 is
    · refine ((hst n hn).tendsto hLf hd hsum h0 hμ0 hκ is
        fun x i => rJ_tendsto hLc hLf hcp p.smooth q.smooth p.cvg q.cvg hn is x i).congr' ?_
      filter_upwards [he] with m h2
      exact (h2 n hn _).symm
  refine ((act_good W0.toLocalTerms hd p hθ hM hμ hκ hc).add hρ).congr ?_
  filter_upwards [p.smooth, p.zero, q.smooth, q.zero] with m h1 h2 h3 h4 is
  filter_upwards [rhoF_slice (hcp m) hδ hR h1 h2 h3 h4] with s hs
  have h5 := onTorus_slice W0.toLocalTerms (expField (γ m s)) (lk is) (bs is)
  unfold dirDeriv
  rw [← add_apply, ← fun_iteratedFDeriv_add_apply h5 (hs (lk is) (bs is))]
  rfl

end Phi

/-! ## The vertices of `-log 𝔥` -/

section Haar

end Haar

end YMFlow.Lib.Critical

end

-- from `YMFlow.M3.Proofs.FieldEnergyS.CellV`
section

open Filter Topology
open scoped Classical

namespace YMFlow.Lib.Critical
open YMFlow.Lib.Taylor (phiT rB aT)

variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ}

/-- The coefficients along a line. -/
theorem chJ_line {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {φ : E → ℝ} (hφ : ContDiffAt ℝ 2 φ 0) {w : E}
    {p : ℕ → E} (h1 : p 1 = w) (h2 : p 2 = 0) {n : ℕ} (hn : n ≤ 2) : chJ φ p n = taylorCoeff n fun t : ℝ => φ (t • w) := by
  rw [tc_chJ hφ (line_smooth w) (zero_smul ℝ w) hn]
  have hd : deriv (fun t : ℝ => t • w) = fun _ => w := by
    funext t
    have := ((hasDerivAt_id t).smul_const w).deriv
    simpa using this
  have e1 : jetV (fun t : ℝ => t • w) 1 = w := by simp only [jetV, hd]
  have e2 : jetV (fun t : ℝ => t • w) 2 = 0 := by simp only [jetV, hd, deriv_const, smul_zero]
  interval_cases n
  · rfl
  · simp only [chJ, h1, e1]
  · simp only [chJ, h1, h2, e1, e2]

/-- The coefficients of `t ↦ tA`. -/
def uA (A : Field ℤ (Lie N)) : ℕ → FLab N → ℝ := lnJ fun ℓ => crd A ℓ

theorem pZ_uA (A : Field ℤ (Lie N)) (j : ℕ) : pZ (uA A) j = if j = 1 then A else 0 := by
  funext e
  unfold pZ uA lnJ
  split_ifs with h
  · exact (lieBasis N).sum_repr' (A e)
  · simp

/-- **The limit of one term at `Ã^{(1)}`.** -/
theorem wZ_A1 (K : Construction N ε) (X : Lie N) (W : LocalTerms N c Cj) (χ : Pt ℤ → Prop) {n : ℕ} (hn : n ≤ 2) {d : ℕ}
    (is : Fin d → FLab N) (x : Pt ℤ) (S : Finset (Link ℤ)) :
    wZ W χ (uA (aT K.b X)) n is x S = if χ x then taylorCoeff n (fun t =>
      dirDeriv (fun A => W.a S (translate x (expMul A (magTilde K.b X t)))) 0 (lk is) (bs is)) else 0 := by
  unfold wZ
  split_ifs with h
  swap
  · rfl
  obtain ⟨δ, C, hδ, hC, hW, hJ⟩ := act_consts (N := N) (c := c) (Cj := Cj) d
  have h1 := dterm_line K X W d hδ hJ (lk is) (bs is) (x, S) 0
  simp only [sub_zero, YMFlow.Lib.Taylor.magTilde_zero, YMFlow.Lib.Laplace.translate_one] at h1
  rw [YMFlow.Lib.Misc.taylorCoeff_congr h1 n]
  refine chJ_line (hW W S 1 _ 0 (by simpa using hδ) 2 le_rfl).1 ?_ ?_ hn
  · rw [pZ_uA, if_pos rfl]
  · rw [pZ_uA, if_neg (by norm_num)]; rfl

/-- **The vertices of an action at `Ã^{(1)}`.** -/
theorem act_A1 (K : Construction N ε) {X : Lie N} (hX : ‖X‖ = 1) (W : LocalTerms N c Cj) {n : ℕ} (hn : n ≤ 2) {d : ℕ}
    [NeZero d] (is : Fin d → FLab N) :
    ∑' q : Pt ℤ × Finset (Link ℤ), wZ W (fun _ => True) (uA (aT K.b X)) n is q.1 q.2 =
      taylorCoeff n fun t => actionDerivZ W (magTilde K.b X t) (lk is) (bs is) := by
  obtain ⟨δ, C, hδ, hC, hW⟩ := YMFlow.Lib.Taylor.wterm_bound (N := N) (c := c) (Cj := Cj) d n
  obtain ⟨δ', C', hδ', hC', hJ⟩ := YMFlow.Lib.Taylor.jet_bound (N := N) d
  have hJ' : WJ N d δ' := fun S f hd hs U₀ a₀ ha => (hJ S f hd hs U₀ a₀ ha).1
  set r₀ : Fin d := ⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩
  have hbd := dterm_deriv_le K X hX W d n hδ hδ' (hW W) hJ' hC (lk is) (bs is) r₀
  have hT := YMFlow.Lib.Taylor.taylorCoeff_tsum (by norm_num : (-1 : ℝ) < 0) one_pos
    (fun q t₀ _ => (dterm_contDiff K X W d n hδ hδ' (hW W) hJ' (lk is) (bs is) q t₀).contDiffWithinAt) _
    (fun i _ => (wtd_sum W (d + n) (4 * (d + n) + i) (lk is) r₀).1.mul_left _) fun i hi q t₀ _ => hbd i hi q t₀
  unfold actionDerivZ
  rw [hT]
  exact tsum_congr fun q => by rw [wZ_A1 K X W _ hn, if_pos trivial]

end YMFlow.Lib.Critical

end
