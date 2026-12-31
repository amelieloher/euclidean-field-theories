module

public import YMFlow.Lib.Ward.Ward12
public import YMFlow.Lib.Ward.RJ1

/-!
# YMFlow.Lib.Ward.RP1

Library subject `Ward`: `isPair_fund` with `gg_S` and `gg_n`, used by M3, and the proof
declarations they need that are not in the library, copied here unchanged except for their names.
Sources: `YMFlow.M3.Proofs.Reduction.{Pair, Lns, Base, Mm, Eng, Two}` and `YMFlow.M3.Proofs.Reduction.W.{GV, GD, CvL, OneA}`.

The vector fields of the reduction are not asked the divergence identity: `GaugeV_Reduction` has five fields, the library's
`GaugeV` (of l.ward) six, so it and its lemmas are renamed `GaugeV_Reduction`, `GaugeV_Reduction.dD0`, … . One proof differs from
its source: `decD` (see there).
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Ward

open YMFlow

/-! ### From `YMFlow.M3.Proofs.Reduction.Eng` -/

section


theorem wt_nn (x : Dir → ℝ) : 0 ≤ 1 + enorm4 x := by linarith [YMFlow.Lib.Misc.enorm4_nonneg x]

theorem wt_one (x : Dir → ℝ) : 1 ≤ 1 + enorm4 x := by linarith [YMFlow.Lib.Misc.enorm4_nonneg x]

end

/-! ### From `YMFlow.M3.Proofs.Reduction.Two` -/

section


/-- Decay faster than every power of the distance, with a power of the weight of the first label. -/
def DecL {α β : Type} (pa : α → Dir → ℝ) (pb : β → Dir → ℝ) (L : α → β → T3) : Prop :=
  ∃ m : ℕ, ∀ K : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ a b, n3 (L a b) * dd (pa a) (pb b) ^ K ≤ C * (1 + enorm4 (pa a)) ^ m

end

/-! ### From `YMFlow.M3.Proofs.Reduction.Mm` -/

section

variable {α β γ : Type} {pa : α → Dir → ℝ} {pb : β → Dir → ℝ} {pc : γ → Dir → ℝ}

/-- A line of polynomial growth times a line decaying from its second label. -/
theorem mm_gg_dec (hb : IsWt fun b => 1 + enorm4 (pb b)) {f : α → β → T3} {g : β → γ → T3}
    (hf : GG (fun a => 1 + enorm4 (pa a)) (fun b => 1 + enorm4 (pb b)) f) (hg : DecL pc pb fun c b => g b c) :
    (∀ a c, Summable fun b => n3 (f a b) * n3 (g b c)) ∧
      GG (fun a => 1 + enorm4 (pa a)) (fun c => 1 + enorm4 (pc c)) (mm f g) := by
  obtain ⟨K, C, hC, hk⟩ := hf
  obtain ⟨mg, hmg⟩ := hg
  obtain ⟨Cg, hCg, kg⟩ := hmg (K + 6)
  have key : ∀ a b c, n3 (f a b) * n3 (g b c) * (1 + enorm4 (pb b)) ^ 6 ≤
      C * Cg * ((1 + enorm4 (pa a)) ^ K * (1 + enorm4 (pc c)) ^ (K + 6 + mg)) := fun a b c => by
    have wa := wt_nn (pa a)
    have wb := wt_nn (pb b)
    have wc := wt_nn (pc c)
    have hw : 1 + enorm4 (pb b) ≤ (1 + enorm4 (pc c)) * dd (pc c) (pb b) := w_le_dd _ _
    calc n3 (f a b) * n3 (g b c) * (1 + enorm4 (pb b)) ^ 6 ≤ C * ((1 + enorm4 (pa a)) ^ K * (1 + enorm4 (pb b)) ^ K) * n3 (g b c) * (1 + enorm4 (pb b)) ^ 6 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hk a b) (n3_nonneg _)) (pow_nonneg wb 6)
      _ = C * (1 + enorm4 (pa a)) ^ K * (n3 (g b c) * (1 + enorm4 (pb b)) ^ (K + 6)) := by ring
      _ ≤ C * (1 + enorm4 (pa a)) ^ K * (n3 (g b c) * ((1 + enorm4 (pc c)) * dd (pc c) (pb b)) ^ (K + 6)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ wb hw _) (n3_nonneg _))
            (mul_nonneg hC (pow_nonneg wa _))
      _ = C * (1 + enorm4 (pa a)) ^ K * (1 + enorm4 (pc c)) ^ (K + 6) * (n3 (g b c) * dd (pc c) (pb b) ^ (K + 6)) := by
          rw [mul_pow]; ring
      _ ≤ C * (1 + enorm4 (pa a)) ^ K * (1 + enorm4 (pc c)) ^ (K + 6) * (Cg * (1 + enorm4 (pc c)) ^ mg) :=
          mul_le_mul_of_nonneg_left (kg c b) (mul_nonneg (mul_nonneg hC (pow_nonneg wa _)) (pow_nonneg wc _))
      _ = _ := by ring
  have key' : ∀ a b c, n3 (f a b * g b c) * (1 + enorm4 (pb b)) ^ 6 ≤
      C * Cg * ((1 + enorm4 (pa a)) ^ K * (1 + enorm4 (pc c)) ^ (K + 6 + mg)) := fun a b c =>
    (mul_le_mul_of_nonneg_right (n3_mul_le _ _) (pow_nonneg (wt_nn _) 6)).trans (key a b c)
  refine ⟨fun a c => (hb.summable_of (fun b => mul_nonneg (n3_nonneg _) (n3_nonneg _)) (key a · c)).1, K + 6 + mg, C * Cg * IsWt.Z (fun b => 1 + enorm4 (pb b)),
    mul_nonneg (mul_nonneg hC hCg) hb.Z_nonneg, fun a c => ?_⟩
  refine (hb.sm_of (key' a · c)).2.trans ?_
  have p : (1 + enorm4 (pa a)) ^ K ≤ (1 + enorm4 (pa a)) ^ (K + 6 + mg) :=
    pow_le_pow_right₀ (wt_one _) (by omega)
  have := wt_nn (pc c)
  calc C * Cg * ((1 + enorm4 (pa a)) ^ K * (1 + enorm4 (pc c)) ^ (K + 6 + mg)) * IsWt.Z (fun b => 1 + enorm4 (pb b))
      = C * Cg * IsWt.Z (fun b => 1 + enorm4 (pb b)) * ((1 + enorm4 (pa a)) ^ K * (1 + enorm4 (pc c)) ^ (K + 6 + mg)) := by
        ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right p (by positivity))
        (mul_nonneg (mul_nonneg hC hCg) hb.Z_nonneg)

end

/-! ### From `YMFlow.M3.Proofs.Reduction.W.GV` -/

section

open scoped Matrix.Norms.Frobenius Topology ContDiff
open Filter
variable {N : ℕ}

/-- The gauge vector fields and the Haar densities of a space of fields, at the parameter `t`. -/
structure GaugeV_Reduction {Ix : Type} (supp : Pt ℤ → Finset Ix) (v : Ix → GLab N → ℝ → Lie N → Lie N)
    (h : Ix → ℝ → Lie N → ℝ) : Prop where
  off : ∀ k φ t, k ∉ supp φ.1 → v k φ t = fun _ => 0
  sm : ∀ k φ t (n : ℕ), ContDiffAt ℝ n (v k φ t) 0
  comm : ∀ k φ ψ t, ∀ᶠ Y in 𝓝 (0 : Lie N), fderiv ℝ (v k ψ t) Y (v k φ t Y) - fderiv ℝ (v k φ t) Y (v k ψ t Y) =
    ∑ c, sC φ c ψ • v k (φ.1, c) t Y
  hsm : ∀ k t (n : ℕ), ContDiffAt ℝ n (h k t) 0
  hD : ∀ k t, fderiv ℝ (h k t) 0 = 0

/-- The vector fields of one lattice. -/
theorem vL_off (X : Lie N) (k : Link ℤ) (φ : GLab N) (t : ℝ) (hk : k ∉ YMFlow.Lib.Misc.sL φ.1) : vL X k φ t = fun _ => 0 := by
  funext Y
  unfold vL
  rw [gZ_off X t _ hk, YMFlow.Lib.Taylor.ww_zero, map_zero]

theorem vL_sm (X : Lie N) (k : Link ℤ) (φ : GLab N) (t : ℝ) (n : ℕ) : ContDiffAt ℝ n (vL X k φ t) 0 := by
  have cP : ∀ k t (n : WithTop ℕ∞), ContDiff ℝ n (YMFlow.Lib.SUChart.matActLin (Upsilon X t (ptR k.1) (midpt k)) : Lie N → Lie N) :=
    fun k t n => (YMFlow.Lib.SUChart.matActLin _).contDiff
  have h1 : ContDiffAt ℝ n (YMFlow.Lib.Taylor.ww (gZ X t k φ.1 (lieBasis N φ.2))) (YMFlow.Lib.SUChart.matActLin (Upsilon X t (ptR k.1) (midpt k)) 0) := by
    rw [map_zero]; exact YMFlow.Lib.Taylor.contDiffAt_ww _ n
  have h2 := h1.comp (0 : Lie N) (cP k t n).contDiffAt
  exact (YMFlow.Lib.SUChart.matActLin (Upsilon X t (midpt k) (ptR k.1))).contDiff.contDiffAt.comp _ h2

theorem vL_comm (X : Lie N) (k : Link ℤ) (φ ψ : GLab N) (t : ℝ) :
    ∀ᶠ Y in 𝓝 (0 : Lie N), fderiv ℝ (vL X k ψ t) Y (vL X k φ t Y) - fderiv ℝ (vL X k φ t) Y (vL X k ψ t Y) =
      ∑ c, sC φ c ψ • vL X k (φ.1, c) t Y := by
  have T : ∀ k t, Tendsto (YMFlow.Lib.SUChart.matActLin (Upsilon X t (ptR k.1) (midpt k))) (𝓝 0) (𝓝 (0 : Lie N)) := fun k t => tendsto_matActL _
  filter_upwards [(T k t).eventually (YMFlow.Lib.Taylor.eventually_good2 (gZ X t k φ.1 (lieBasis N φ.2)) (gZ X t k ψ.1 (lieBasis N ψ.2)))]
    with Y hY
  rw [fderiv_vL X k ψ t hY.2.2, fderiv_vL X k φ t hY.2.1]
  unfold vL
  rw [YMFlow.Lib.SUChart.PQ, YMFlow.Lib.SUChart.PQ, ← map_sub, YMFlow.Lib.Taylor.ww_comm hY.1 _ _ hY.2.1 hY.2.2, gZ_br, YMFlow.Lib.OneStep.ww_sum, map_sum]
  exact Finset.sum_congr rfl fun c _ => map_smul _ _ _

/-- The vector fields of one lattice with the Haar density `0` (no divergence identity). -/
theorem gaugeV_zero (X : Lie N) : GaugeV_Reduction (YMFlow.Lib.Misc.sL) (vL X) (fun _ _ _ => 0) :=
  ⟨fun k φ t hk => vL_off X k φ t hk, fun k φ t n => vL_sm X k φ t n, fun k φ ψ t => vL_comm X k φ ψ t,
    fun _ _ _ => contDiffAt_const, fun _ _ => fderiv_const_apply _⟩

end

/-! ### From `YMFlow.M3.Proofs.Reduction.W.GD` -/

section

open scoped Matrix.Norms.Frobenius Topology ContDiff
open Filter
variable {N : ℕ} {Ix : Type} [DecidableEq Ix]
variable {v : Ix → GLab N → ℝ → Lie N → Lie N} {h : Ix → ℝ → Lie N → ℝ} {supp : Pt ℤ → Finset Ix}

omit [DecidableEq Ix] in
theorem GaugeV_Reduction.off0 (g : GaugeV_Reduction supp v h) {k : Ix × LieIdx N} {φ : GLab N} (hk : k.1 ∉ supp φ.1) (t : ℝ) :
    vD0 v k φ t = 0 := by
  unfold vD0; rw [g.off _ _ t hk, inner_zero_right]

omit [DecidableEq Ix] in
theorem GaugeV_Reduction.cd (g : GaugeV_Reduction supp v h) (k : Ix) (φ : GLab N) (t : ℝ) (γ : LieIdx N) (n : ℕ) :
    ContDiffAt ℝ n (fun Y => inner ℝ (lieBasis N γ) (v k φ t Y)) 0 :=
  contDiffAt_const.inner ℝ (g.sm k φ t n)

omit [DecidableEq Ix] in
theorem GaugeV_Reduction.df (g : GaugeV_Reduction supp v h) (k : Ix) (φ : GLab N) (t : ℝ) :
    ∀ᶠ Y in 𝓝 (0 : Lie N), HasFDerivAt (v k φ t) (fderiv ℝ (v k φ t) Y) Y :=
  ((g.sm k φ t 1).eventually (by simp)).mono fun Y hY => (hY.differentiableAt (by simp)).hasFDerivAt

omit [DecidableEq Ix] in
theorem GaugeV_Reduction.ddf (g : GaugeV_Reduction supp v h) (k : Ix) (φ : GLab N) (t : ℝ) :
    HasFDerivAt (fderiv ℝ (v k φ t)) (fderiv ℝ (fderiv ℝ (v k φ t)) 0) 0 :=
  (((g.sm k φ t 2).fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt

/-- The list derivatives of the components of `𝒟`. -/
theorem GaugeV_Reduction.dD0 (g : GaugeV_Reduction supp v h) (k : Ix × LieIdx N) (φ : GLab N) (t : ℝ) :
    YMFlow.Lib.Taylor.dD (fun A : Ix → Lie N => inner ℝ (lieBasis N k.2) (v k.1 φ t (A k.1))) 0 [] = vD0 v k φ t := by
  have _ := g
  rw [YMFlow.Lib.Taylor.dD_nil]; rfl

theorem GaugeV_Reduction.dD1 (g : GaugeV_Reduction supp v h) (i k : Ix × LieIdx N) (φ : GLab N) (t : ℝ) :
    YMFlow.Lib.Taylor.dD (fun A : Ix → Lie N => inner ℝ (lieBasis N k.2) (v k.1 φ t (A k.1))) 0 [dL i] = vD1 v i k φ t := by
  rw [dD_link_one (f := fun Y => inner ℝ (lieBasis N k.2) (v k.1 φ t Y)) k.1 _ (by exact_mod_cast g.cd k.1 φ t k.2 1)]
  unfold vD1
  have e := ((innerSL ℝ (lieBasis N k.2)).hasFDerivAt (x := v k.1 φ t 0)).comp (0 : Lie N) (g.df k.1 φ t).self_of_nhds
  have e2 : fderiv ℝ (fun Y => inner ℝ (lieBasis N k.2) (v k.1 φ t Y)) 0 (lieBasis N i.2) =
      inner ℝ (lieBasis N k.2) (fderiv ℝ (v k.1 φ t) 0 (lieBasis N i.2)) :=
    congrArg (fun L => L (lieBasis N i.2)) (HasFDerivAt.fderiv (f := fun Y => inner ℝ (lieBasis N k.2) (v k.1 φ t Y)) e)
  rw [e2]

theorem GaugeV_Reduction.dD2 (g : GaugeV_Reduction supp v h) (i j k : Ix × LieIdx N) (φ : GLab N) (t : ℝ) :
    YMFlow.Lib.Taylor.dD (fun A : Ix → Lie N => inner ℝ (lieBasis N k.2) (v k.1 φ t (A k.1))) 0 [dL i, dL j] = vD2 v i j k φ t := by
  rw [dD_link_two (f := fun Y => inner ℝ (lieBasis N k.2) (v k.1 φ t Y)) k.1 _ _ (by exact_mod_cast g.cd k.1 φ t k.2 2)]
  unfold vD2
  have e : fderiv ℝ (fun Y => inner ℝ (lieBasis N k.2) (v k.1 φ t Y)) =ᶠ[𝓝 0]
      fun Y => (innerSL ℝ (lieBasis N k.2)).comp (fderiv ℝ (v k.1 φ t) Y) := by
    filter_upwards [g.df k.1 φ t] with Y hY
    exact (((innerSL ℝ (lieBasis N k.2)).hasFDerivAt (x := v k.1 φ t Y)).comp Y hY).fderiv
  have e3 := ((ContinuousLinearMap.compL ℝ (Lie N) (Lie N) ℝ (innerSL ℝ (lieBasis N k.2))).hasFDerivAt
    (x := fderiv ℝ (v k.1 φ t) 0)).comp (0 : Lie N) (g.ddf k.1 φ t)
  have e2 : fderiv ℝ (fderiv ℝ fun Y => inner ℝ (lieBasis N k.2) (v k.1 φ t Y)) 0 (lieBasis N i.2) (lieBasis N j.2) =
      inner ℝ (lieBasis N k.2) (fderiv ℝ (fderiv ℝ (v k.1 φ t)) 0 (lieBasis N i.2) (lieBasis N j.2)) := by
    rw [e.fderiv_eq]
    exact congrArg (fun L => L (lieBasis N i.2) (lieBasis N j.2)) (HasFDerivAt.fderiv e3)
  show (if i.1 = k.1 ∧ j.1 = k.1 then _ else 0) = _
  rw [e2]

end

/-! ### From `YMFlow.M3.Proofs.Reduction.W.CvL` -/

section

open scoped Topology Matrix.Norms.Frobenius
open Filter
variable {N : ℕ}

/-- **Covariance on one lattice.** -/
theorem gaugeC_cv (X : Lie N) (u : Pt ℤ) (k : Link ℤ) (x : Pt ℤ) (β : LieIdx N) (t : ℝ) :
    ∀ᶠ Y in 𝓝 (0 : Lie N), vL X (linkSites.shift u k) (ptSites.shift u x, β) t Y =
      YMFlow.Lib.SUChart.matActLin (YMFlow.Lib.Taylor.phT X t u (linkSites.pos k)).transpose
        (∑ d, YMFlow.Lib.Taylor.phT X t u (ptSites.pos x) d β • vL X k (x, d) t (YMFlow.Lib.SUChart.matActLin (YMFlow.Lib.Taylor.phT X t u (linkSites.pos k)) Y)) := by
    have T : Tendsto (fun Y => YMFlow.Lib.SUChart.matActLin (Upsilon X t (ptR k.1) (midpt k)) (YMFlow.Lib.SUChart.matActLin (YMFlow.Lib.Taylor.phT X t u (midpt k)) Y)) (𝓝 0) (𝓝 0) :=
      (tendsto_matActL _).comp (tendsto_matActL _)
    filter_upwards [T.eventually (ww_ad (gU X t u k.1) (∑ d, YMFlow.Lib.Taylor.phT X t u (ptR x) d β • gZ X t k x (lieBasis N d)))] with Y hY
    show YMFlow.Lib.SUChart.matActLin (Upsilon X t (midpt (YMFlow.Lib.Misc.tl u k)) (ptR (YMFlow.Lib.Misc.tl u k).1)) (YMFlow.Lib.Taylor.ww (gZ X t (YMFlow.Lib.Misc.tl u k) (x + u) (lieBasis N β))
      (YMFlow.Lib.SUChart.matActLin (Upsilon X t (ptR (YMFlow.Lib.Misc.tl u k).1) (midpt (YMFlow.Lib.Misc.tl u k))) Y)) = YMFlow.Lib.SUChart.matActLin (YMFlow.Lib.Taylor.phT X t u (midpt k)).transpose
        (∑ d, YMFlow.Lib.Taylor.phT X t u (ptR x) d β • vL X k (x, d) t (YMFlow.Lib.SUChart.matActLin (YMFlow.Lib.Taylor.phT X t u (midpt k)) Y))
    have e : YMFlow.Lib.SUChart.matActLin (Upsilon X t (ptR (YMFlow.Lib.Misc.tl u k).1) (midpt (YMFlow.Lib.Misc.tl u k))) Y = adSU (gU X t u k.1)
        (YMFlow.Lib.SUChart.matActLin (Upsilon X t (ptR k.1) (midpt k)) (YMFlow.Lib.SUChart.matActLin (YMFlow.Lib.Taylor.phT X t u (midpt k)) Y)) := by
      rw [← YMFlow.Lib.Taylor.Ex_conj_Upsilon]
      show matAct _ _ = adSU (expSU _) _
      rw [YMFlow.Lib.SUChart.adSU_expSU_eq, YMFlow.Lib.SUChart.matAct_mul, YMFlow.Lib.SUChart.matAct_mul]; rfl
    rw [e, gZ_shift, hY, YMFlow.Lib.OneStep.ww_sum]
    have e2 : ∀ V, YMFlow.Lib.SUChart.matActLin (Upsilon X t (midpt (YMFlow.Lib.Misc.tl u k)) (ptR (YMFlow.Lib.Misc.tl u k).1)) (adSU (gU X t u k.1) V) =
        YMFlow.Lib.SUChart.matActLin (YMFlow.Lib.Taylor.phT X t u (midpt k)).transpose (YMFlow.Lib.SUChart.matActLin (Upsilon X t (midpt k) (ptR k.1)) V) := fun V => by
      show matAct _ (adSU (expSU _) _) = matAct _ (matAct _ _)
      rw [YMFlow.Lib.SUChart.adSU_expSU_eq, ← YMFlow.Lib.SUChart.matAct_mul, ← YMFlow.Lib.SUChart.matAct_mul, Upsilon_shift_Ex]
    rw [e2, map_sum]
    simp only [map_smul]
    rfl

/-- Covariance with the Haar density `0`. -/
theorem gaugeC_zero (X : Lie N) : GaugeC X linkSites ptSites (vL X) (fun _ _ _ => (0 : ℝ)) where
  cv := gaugeC_cv X
  ch _ _ _ := Eventually.of_forall fun _ => rfl

end

/-! ### From `YMFlow.M3.Proofs.Reduction.W.OneA` -/

section

open scoped Topology
open Filter
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

theorem gaugeT_one' (X : Lie N) : (∀ k φ, ContDiffAt ℝ 2 (vD0 (vL X) k φ) 0) ∧
    (∀ i k φ, ContDiffAt ℝ 2 (vD1 (vL X) i k φ) 0) ∧ (∀ i j k φ, ContDiffAt ℝ 2 (vD2 (vL X) i j k φ) 0) := by
  refine ⟨fun k φ => ?_, fun i k φ => ?_, fun i j k φ => ?_⟩
  · rw [show vD0 (vL X) k φ = YMFlow.Lib.Taylor.dF X [] k φ from funext fun t => ((gaugeV_zero X).dD0 k φ t).symm.trans (vDl_one X [] k φ t)]
    exact contDiffAt_dF X _ _ _ _
  · rw [show vD1 (vL X) i k φ = YMFlow.Lib.Taylor.dF X [dL i] k φ from
      funext fun t => ((gaugeV_zero X).dD1 i k φ t).symm.trans (vDl_one X [i] k φ t)]
    exact contDiffAt_dF X _ _ _ _
  · rw [show vD2 (vL X) i j k φ = YMFlow.Lib.Taylor.dF X [dL i, dL j] k φ from
      funext fun t => ((gaugeV_zero X).dD2 i j k φ t).symm.trans (vDl_one X [i, j] k φ t)]
    exact contDiffAt_dF X _ _ _ _

/-- The gauge transformations with the Haar density `0`. -/
theorem gaugeT_zero (X : Lie N) : GaugeT (vL X) (fun _ _ _ => (0 : ℝ)) where
  c0 := (gaugeT_one' X).1
  c1 := (gaugeT_one' X).2.1
  c2 := (gaugeT_one' X).2.2
  ch i j := by
    unfold vH2
    split_ifs
    · exact contDiffAt_const
    · exact contDiffAt_const

end

/-! ### From `YMFlow.M3.Proofs.Reduction.Base` -/

section

open scoped Topology
open Filter
variable {N : ℕ} {c₀ c₁ : ℝ} {Cj₀ Cj₁ : ℕ → ℝ}

/-- The bundle of the vertices on one lattice with the Haar density `0` (it needs no chart). -/
abbrev vZ (W0 : LocalTerms N c₀ Cj₀) (W1 : LocalTerms N c₁ Cj₁) (X : Lie N) : VD (FLab N) (GLab N) :=
  mkVD (wS linkSites) (wS ptSites) YMFlow.Lib.Misc.sL (vL X) (fun _ _ _ => 0) (PhL W0 X) (PhL W1 X)

end

/-! ### From `YMFlow.M3.Proofs.Reduction.Lns` -/

section

variable {N : ℕ} {c₀ c₁ : ℝ} {Cj₀ Cj₁ : ℕ → ℝ}

theorem vD_eq (W0 : LocalTerms N c₀ Cj₀) (W1 : LocalTerms N c₁ Cj₁) (X : Lie N) :
    (vZ W0 W1 X).D = tl (Dker0 X).lab := by
  funext k φ
  exact ((dV_one X ![] k φ).trans (congrArg tT (funext fun t => (gaugeV_zero X).dD0 k φ t))).symm

/-- Decay of a vertex of `Str` as a line. -/
theorem decL_of_dec {α β : Type} {pa : α → Dir → ℝ} {pb : β → Dir → ℝ} {L : α → β → T3} {w : α → ℝ}
    (hw : ∀ a, w a = 1 + enorm4 (pa a))
    (h : Dec (fun p : α × β => L p.1 p.2) (fun p => dd (pa p.1) (pb p.2)) fun p => w p.1) : DecL pa pb L := by
  obtain ⟨m, hm⟩ := h
  refine ⟨m, fun K => ?_⟩
  obtain ⟨C, hC, hk⟩ := hm K
  exact ⟨C, hC, fun a b => (hk (a, b)).trans (le_of_eq (by simp only [hw]))⟩

/-- The decay of `𝒟`. (The source proof goes through the whole bundle of the vertices, `str_zero`, whose proof is that of
`mkVD_str`; only its component `D` is used, and it is proved here directly from the covariance and the support of `𝒟`.) -/
theorem decD (W0 : LocalTerms N c₀ Cj₀) (W1 : LocalTerms N c₁ Cj₁) (X : Lie N) :
    DecL (fun p : FLab N => midpt p.1) (fun p : GLab N => ptR p.1) (tl (Dker0 X).lab) := by
  rw [← vD_eq W0 W1 X]
  have gt := gaugeT_zero X
  have gc := gaugeC_zero X
  have cvD : C2 X linkSites ptSites (vZ W0 W1 X).D := fun u s x r β => by
    refine (congrArg tT (funext fun t => gc.r0 u s x r β t)).trans ?_
    exact tT_ph (fun _ => cd_ph (fun _ => gt.c0 _ _) _ _ _ _) (fun _ => tT_ph (fun _ => gt.c0 _ _) (fun _ => rfl) _ _ _ _) _ _ _ _
  refine decL_of_dec (w := fun p : FLab N => 1 + enorm4 (midpt p.1)) (fun _ => rfl) ?_
  refine cvD.dec sok_link (cell_one (N := N)).cel sok_pt fun i K => ?_
  refine YMFlow.Lib.Taylor.bdd_of_fin _ (s := {φ : GLab N | i.1 ∈ YMFlow.Lib.Misc.sL φ.1}) ?_ fun φ hφ => ?_
  · exact ((YMFlow.Lib.Misc.finite_linksAt i.1).prod (Set.finite_univ (α := LieIdx N))).subset fun φ hφ => ⟨hφ, trivial⟩
  · have : (vZ W0 W1 X).D i φ = 0 := (congrArg tT (funext fun t => (gaugeV_zero X).off0 hφ t)).trans tT_zero
    rw [this, n3_zero, zero_mul]

/-- `𝒟*` has finite range: the products with it converge. -/
theorem nn_adj {S : Type} (F : TKer N S (Pt ℤ)) (X : Lie N) : NN F (Dker0 X).adj := by
  intro p q
  refine summable_of_ne_finset_zero (s := ({q.1.1, q.1.tgt} : Finset (Pt ℤ)) ×ˢ Finset.univ) fun r hr => ?_
  have h1 : q.1.1 ≠ r.1 := fun e => hr (Finset.mem_product.2 ⟨by simp [e], Finset.mem_univ _⟩)
  have h2 : q.1.tgt ≠ r.1 := fun e => hr (Finset.mem_product.2 ⟨by simp [e], Finset.mem_univ _⟩)
  have : tl (Dker0 X).adj.lab r q = 0 := T3.ext fun n => by
    show Dker0 X n q.1 r.1 q.2 r.2 = 0
    rw [YMFlow.Lib.SUChart.Dker0_eq_zero X n q.1 h1 h2]; rfl
  rw [this, n3_zero, mul_zero]

theorem nOf_lab (X : Lie N) (F : TKer N (Pt ℤ) (Pt ℤ)) :
    tl (YMFlow.M3.nOf X F).labGF = mm (tl F.lab) (tl (Dker0 X).adj.lab) :=
  (nn_adj F X).mul_lab

end

/-! ### From `YMFlow.M3.Proofs.Reduction.Pair` -/

section

variable {N : ℕ} {c₀ : ℝ} {Cj₀ : ℕ → ℝ}

theorem one_mulSummable {S' : Type} {S : Type} [DecidableEq S] (F : TKer N S S') :
    (TKer.one : TKer N S S).MulSummable F := by
  intro a b s s'' α β
  refine summable_of_ne_finset_zero (s := {s}) fun s' hs' => ?_
  have : s ≠ s' := fun h => hs' (by simp [h])
  simp [TKer.one, this]

theorem one_mul_ker {S' : Type} {S : Type} [DecidableEq S] (F : TKer N S S') :
    (TKer.one : TKer N S S).mul F = F := by
  funext n s s''
  have e : ∀ a b : Fin 3, ∑' s', (TKer.one : TKer N S S) a s s' * F b s' s'' =
      if a = 0 then F b s s'' else 0 := fun a b => by
    rw [tsum_eq_single s fun s' hs' => by simp [TKer.one, Ne.symm hs']]
    by_cases ha : a = 0 <;> simp [TKer.one, ha]
  simp only [TKer.mul, e]
  fin_cases n <;> simp [Fin.sum_univ_three]

end

/-! ### From `YMFlow.M3.Proofs.Reduction.Pair` -/

section

variable {N : ℕ} {c₀ : ℝ} {Cj₀ : ℕ → ℝ}
variable {c₁ : ℝ} {Cj₁ : ℕ → ℝ} {W0 : LocalTerms N c₀ Cj₀} {X : Lie N}
  {G : ℝ → TKer N (Link ℤ) (Link ℤ)} {S : ℝ → TKer N (Pt ℤ) (Pt ℤ)} (hF : IsFundSol W0 X G S)
include hF

theorem gg_S {R : ℝ} (hR : 2 ≤ R) : GG (wS ptSites) (wS ptSites) (tl (S R).lab) :=
  gg_of_poly (hF.1 R hR).2.2.2.2.2.1

theorem gg_n (W1 : LocalTerms N c₁ Cj₁) {R : ℝ} (hR : 2 ≤ R) : GG (wS ptSites) (wS linkSites) (tl (YMFlow.M3.nOf X (S R)).labGF) := by
  rw [nOf_lab]
  exact (mm_gg_dec isWt_pt (gg_S hF hR) (decD W0 W1 X)).2

/-- **`(𝒢_R, 𝒩_R)` is a pair.** -/
theorem isPair_fund (W1 : LocalTerms N c₁ Cj₁) {R : ℝ} (hR : 2 ≤ R) : IsPair W0 X (G R) (YMFlow.M3.nOf X (S R)) := by
  obtain ⟨hGs, -, hGm, hSm, hGp, -, -, -, -, -, -, hSDaD, hGK, hDSD, -, -, -, eSDD, eGK, hGi, hSi, hGc, hSc, -, -⟩ :=
    hF.1 R hR
  exact ⟨hGs, hGm, YMFlow.Lib.SUChart.commColourX_of_commCentraliser hGc, hGi, hGp,
    YMFlow.Lib.SUChart.commMagnetic_mul hSm (YMFlow.Lib.SUChart.commMagnetic_adj X) (YMFlow.Lib.SUChart.endSupp_adj X),
    YMFlow.Lib.SUChart.commColourX_mul (YMFlow.Lib.SUChart.commColourX_of_commCentraliser hSc) (YMFlow.Lib.SUChart.commColourX_adj X) (YMFlow.Lib.SUChart.endSupp_adj X),
    nOf_inv X hSi, poly_of_gg (gg_n hF W1 hR), hGK, hDSD, hSDaD, one_mulSummable _, eGK, eSDD, one_mul_ker _⟩

end
end YMFlow.Lib.Ward
