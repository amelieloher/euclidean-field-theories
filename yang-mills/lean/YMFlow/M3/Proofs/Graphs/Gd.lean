module

public import YMFlow.Lib.OneStep.OneStep08
public import YMFlow.Lib.Ward.RL1
public import YMFlow.M3.Proofs.Graphs.Transp

/-!
# x.graphs, stage 6g: `𝒟(A)` at `Ũ^{(t)}` in the transport coordinates

`𝒟_U(A)φ` at the link `e` is the vector field `ww` of the two generators at `A_e` (`gd_ww`), linear in the generators. At `Ũ^{(t)}` it is
the kernel of the fine lattice with the matrix `RM` at the slots and at the link and the matrix `PM` at the point (`rot_D`, `tr_D`).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.Graphs

open YMFlow.Lib.Graphs

open YMFlow YMFlow.Lib.Ward Filter
open YMFlow.Lib.Taylor (dD SmL sliceX fieldsL atI ww phB)
open YMFlow.Lib.SUChart (Ex matActLin)
open scoped Classical Topology

variable {N : ℕ}

/-- `𝒟_U(A)φ` at a link where `A` is `Y`. -/
def GdP (Y : Lie N) : Prop := ∀ (U : Field ℤ (YMFlow.SU N)) (A : Field ℤ (Lie N)) (φ : Pt ℤ → Lie N) (e : Link ℤ), A e = Y →
    gaugeDerivD U A φ e = ww (φ e.1, adSU (U e) (φ e.tgt)) Y

/-- **`𝒟_U(A)φ` at a link** for small `A` there. -/
theorem gd_ww : ∀ᶠ Y in 𝓝 (0 : Lie N), GdP Y := by
  filter_upwards [YMFlow.Lib.Taylor.eventually_good] with Y hY U A φ e hA
  have h := (hY.hasDerivAt_log (φ e.1, adSU (U e) (φ e.tgt))).deriv
  rw [← h]
  unfold gaugeDerivD
  refine congrArg (fun f => deriv f 0) (funext fun s => ?_)
  refine (YMFlow.Lib.Taylor.logSU_eq_logM _).trans ?_
  show YMFlow.Lib.SUChart.skewL N _ = _
  refine congrArg (fun V : YMFlow.SU N => YMFlow.Lib.SUChart.skewL N (logSeries (V : YMFlow.Lib.SUChart.Mat N))) ?_
  have h1 : (expSU ((-s) • φ e.tgt))⁻¹ = expSU (s • φ e.tgt) := by rw [← YMFlow.Lib.SUChart.expSU_neg, neg_smul, neg_neg]
  simp only [gaugeAct, expMul, YMFlow.Lib.Taylor.cZ, hA, h1]
  rw [mul_assoc (expSU ((-s) • φ e.1)), mul_assoc (expSU Y), YMFlow.Lib.SUChart.mul_expSU, ← YMFlow.Lib.SUChart.adSU_smul]
  group

/-- The two generators at the ends of a link of the gauge parameter `1_x u_β`. -/
def zU (U : Field ℤ (YMFlow.SU N)) (e : Link ℤ) (φ : GLab N) : Lie N × Lie N :=
  ((Pi.single φ.1 (lieBasis N φ.2) : Pt ℤ → Lie N) e.1, adSU (U e) ((Pi.single φ.1 (lieBasis N φ.2) : Pt ℤ → Lie N) e.tgt))

/-- The derivatives of a component of `ww`. -/
def dW (l : List (Link ℤ × Lie N)) (i : FLab N) (Z : Lie N × Lie N) : ℝ :=
  dD (fun A : Field ℤ (Lie N) => inner ℝ (lieBasis N i.2) (ww Z (A i.1))) 0 l

theorem sm_in (Z : Lie N × Lie N) (i : FLab N) (n : ℕ) (l : List (Link ℤ × Lie N)) :
    SmL n (fun A : Field ℤ (Lie N) => inner ℝ (lieBasis N i.2) (ww Z (A i.1))) 0 l :=
  SmL_link ((contDiff_const (c := lieBasis N i.2)).contDiffAt.inner ℝ (YMFlow.Lib.Taylor.contDiffAt_ww Z n)) i.1 l

theorem gdP_ker {Y : Lie N} (h : GdP Y) (U : Field ℤ (YMFlow.SU N)) (i : FLab N) (φ : GLab N) {A : Field ℤ (Lie N)} (hA : A i.1 = Y) :
    gaugeDKer U A i φ = inner ℝ (lieBasis N i.2) (ww (zU U i.1 φ) (A i.1)) := by
  unfold gaugeDKer
  rw [h U A _ i.1 hA, hA]
  refine congrArg (fun Z => inner ℝ (lieBasis N i.2) (ww Z Y)) ?_
  unfold zU
  refine Prod.ext ?_ (congrArg (adSU (U i.1)) ?_) <;> · simp only [Pi.single_apply]; congr

theorem gaugeDDerivZ_eq (U : Field ℤ (YMFlow.SU N)) {d : ℕ} (is : Fin d → FLab N) (i : FLab N) (φ : GLab N) :
    gaugeDDerivZ U is i φ = dW (List.ofFn fun r => ((is r).1, lieBasis N (is r).2)) i (zU U i.1 φ) := by
  have h0 : YMFlow.Lib.Taylor.SliceNhd {A : Field ℤ (Lie N) | GdP (A i.1)} 0 := sliceNhd_coord i.1 (p := GdP) gd_ww
  have h1 : ∀ l : List (Link ℤ × Lie N), dD (fun A : Field ℤ (Lie N) => gaugeDKer U A i φ) 0 l = dW l i (zU U i.1 φ) := fun l =>
    dD_congr h0 (fun A hA => gdP_ker hA U i φ rfl) l
  rw [← h1]
  exact (YMFlow.Lib.Taylor.dD_ofFn_dirDeriv (fun A : Field ℤ (Lie N) => gaugeDKer U A i φ) 0 (fun r => (is r).1) fun r => lieBasis N (is r).2).symm

theorem smC (r : ℝ) (n : ℕ) (l : List (Link ℤ × Lie N)) : SmL n (fun _ : Field ℤ (Lie N) => r) 0 l := by
  unfold SmL
  exact contDiffAt_const (c := r)

theorem dD_cmul {F : Field ℤ (Lie N) → ℝ} {l : List (Link ℤ × Lie N)} (hF : SmL l.length F 0 l) (r : ℝ) :
    dD (fun A => r * F A) 0 l = r * dD F 0 l := by
  unfold dD
  rw [show sliceX (fun A => r * F A) 0 (fieldsL l) = r • sliceX F 0 (fieldsL l) from rfl, iteratedFDeriv_const_smul_apply hF]
  rfl

theorem dW_sum {ι : Type} (s : Finset ι) (a : ι → ℝ) (Z : ι → Lie N × Lie N) (l : List (Link ℤ × Lie N)) (i : FLab N) :
    dW l i (∑ b ∈ s, a b • Z b) = ∑ b ∈ s, a b * dW l i (Z b) := by
  unfold dW
  have e : (fun A : Field ℤ (Lie N) => inner ℝ (lieBasis N i.2) (ww (∑ b ∈ s, a b • Z b) (A i.1))) =
      fun A => ∑ b ∈ s, a b * inner ℝ (lieBasis N i.2) (ww (Z b) (A i.1)) := funext fun A => by
    rw [YMFlow.Lib.OneStep.ww_sum, inner_sum]
    exact Finset.sum_congr rfl fun b _ => inner_smul_right _ _ _
  rw [e, YMFlow.Lib.Taylor.dD_sum s _ l 0 fun b _ => YMFlow.Lib.Taylor.SmL_mul (smC _ _ _) (sm_in _ _ _ _)]
  refine Finset.sum_congr rfl fun b _ => ?_
  exact dD_cmul (sm_in (Z b) i _ l) (a b)

/-! ## The generators at `Ũ^{(t)}` -/

section Tilde

variable (b : ℕ) (X : Lie N)

/-- The rotation of the colours at the point `x`. -/
def PM (t : ℝ) (x : Pt ℤ) : LieEnd N := Ex X (-(phB b x / (b : ℝ) ^ 2) * t)

theorem adSU_gB_inv (t : ℝ) (x : Pt ℤ) (Y : Lie N) : adSU (gB b X t x)⁻¹ Y = matActLin (PM b X t x) Y := by
  rw [gB_eq, YMFlow.Lib.SUChart.expSU_inv, YMFlow.Lib.SUChart.adSU_expSU_eq]
  show matAct _ Y = matAct _ Y
  congr 2
  ring

theorem single_rot (t : ℝ) (φ : GLab N) (y : Pt ℤ) : (Pi.single φ.1 (lieBasis N φ.2) : Pt ℤ → Lie N) y =
    adSU (gB b X t y) (∑ β, PM b X t φ.1 β φ.2 • (Pi.single φ.1 (lieBasis N β) : Pt ℤ → Lie N) y) := by
  by_cases h : y = φ.1
  · subst h
    simp only [Pi.single_eq_same]
    rw [← matActL_basis, ← adSU_gB_inv, YMFlow.Lib.SUChart.adSU_adSU_inv]
  · simp only [Pi.single_eq_of_ne h, smul_zero, Finset.sum_const_zero, YMFlow.Lib.SUChart.adSU_zero]

theorem zU_tilde (t : ℝ) (e : Link ℤ) (φ : GLab N) : zU (magTilde b X t) e φ =
    (adSU (gB b X t e.1) (∑ β, PM b X t φ.1 β φ.2 • YMFlow.Lib.Ward.gZ (fineX b X) t e φ.1 (lieBasis N β)).1,
      adSU (gB b X t e.1) (∑ β, PM b X t φ.1 β φ.2 • YMFlow.Lib.Ward.gZ (fineX b X) t e φ.1 (lieBasis N β)).2) := by
  refine Prod.ext ?_ ?_
  · refine (single_rot b X t φ e.1).trans (congrArg _ ?_)
    rw [Prod.fst_sum]
    rfl
  · show adSU (magTilde b X t e) ((Pi.single φ.1 (lieBasis N φ.2) : Pt ℤ → Lie N) e.tgt) = _
    rw [single_rot b X t φ e.tgt, tilde_gauge]
    show adSU (gB b X t e.1 * magField (fineX b X) t e * (gB b X t e.tgt)⁻¹) _ = _
    rw [Lib.SUChart.adSU_mul, Lib.SUChart.adSU_mul, YMFlow.Lib.SUChart.adSU_inv_adSU, Prod.snd_sum]
    refine congrArg _ ?_
    show YMFlow.Lib.SUChart.adLin _ _ = _
    rw [map_sum]
    exact Finset.sum_congr rfl fun β _ => by rw [map_smul]; rfl

variable {b} (hb : 0 < b) (H : HaarChart N)

include hb in
/-- The component of the vector field at `Ũ^{(t)}`. -/
theorem in_tilde (t : ℝ) (i : FLab N) (φ : GLab N) : ∀ᶠ Y in 𝓝 (0 : Lie N),
    inner ℝ (lieBasis N i.2) (ww (zU (magTilde b X t) i.1 φ) Y) = ∑ γ, RM b X t i.1 γ i.2 * ∑ β, PM b X t φ.1 β φ.2 *
      inner ℝ (lieBasis N γ) (vL (fineX b X) i.1 (φ.1, β) t (matActLin (RM b X t i.1) Y)) := by
  set g := gB b X t i.1.1 with hg
  set Z := ∑ β, PM b X t φ.1 β φ.2 • YMFlow.Lib.Ward.gZ (fineX b X) t i.1 φ.1 (lieBasis N β) with hZ
  have hT : Tendsto (fun Y : Lie N => adSU g⁻¹ Y) (𝓝 0) (𝓝 0) := by
    have h := tendsto_matActL (PM b X t i.1.1)
    exact h.congr fun Y => (adSU_gB_inv b X t i.1.1 Y).symm
  have tr : ∀ Y : Lie N, matActLin (Upsilon (fineX b X) t (ptR i.1.1) (midpt i.1)) (matActLin (RM b X t i.1) Y) = adSU g⁻¹ Y := fun Y =>
    trA_RM hb X t (fun _ => Y) i.1
  filter_upwards [hT.eventually (ww_ad g Z)] with Y h1
  rw [YMFlow.Lib.SUChart.adSU_adSU_inv] at h1
  rw [zU_tilde, h1]
  have h2 : ∀ W : Lie N, inner ℝ (lieBasis N i.2) (adSU g W) =
      ∑ γ, RM b X t i.1 γ i.2 * inner ℝ (lieBasis N γ) (matActLin (Upsilon (fineX b X) t (midpt i.1) (ptR i.1.1)) W) := fun W => by
    have a1 : inner ℝ (lieBasis N i.2) (adSU g W) = inner ℝ (adSU g⁻¹ (lieBasis N i.2)) W := by
      conv_lhs => rw [← YMFlow.Lib.SUChart.adSU_adSU_inv g (lieBasis N i.2)]
      exact YMFlow.Lib.SUChart.ad_inner _ _ _
    rw [a1, ← tr, matActL_basis]
    refine (inner_matAct_left _ _ _).trans ?_
    rw [YMFlow.Lib.Misc.Upsilon_transpose, sum_inner]
    exact Finset.sum_congr rfl fun γ _ => real_inner_smul_left _ _ _
  rw [h2]
  refine Finset.sum_congr rfl fun γ _ => congrArg _ ?_
  rw [hZ, YMFlow.Lib.OneStep.ww_sum, map_sum, inner_sum]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [map_smul, inner_smul_right]
  unfold vL
  rw [tr]

include hb H in
/-- **The derivatives of `𝒟` at `Ũ^{(t)}`.** -/
theorem rot_D (t : ℝ) {d : ℕ} (is : Fin d → FLab N) (i : FLab N) (φ : GLab N) :
    gaugeDDerivZ (magTilde b X t) is i φ = ∑ δ : Fin d → LieIdx N, (∏ r, RM b X t (is r).1 (δ r) (is r).2) *
      ∑ γ, RM b X t i.1 γ i.2 * ∑ β, PM b X t φ.1 β φ.2 * vDl (vL (fineX b X)) (List.ofFn fun r => ((is r).1, δ r)) (i.1, γ) (φ.1, β) t := by
  have sv : ∀ γ β (n : ℕ) (l : List (Link ℤ × Lie N)),
      SmL n (fun A : Field ℤ (Lie N) => inner ℝ (lieBasis N γ) (vL (fineX b X) i.1 (φ.1, β) t (A i.1))) 0 l := fun γ β n l => by
    exact SmL_link (f := fun Y => inner ℝ (lieBasis N γ) (vL (fineX b X) i.1 (φ.1, β) t Y)) ((gaugeV_one H (fineX b X)).cd _ _ _ _ _) i.1 l
  have s2 : ∀ γ (n : ℕ) (l : List (Link ℤ × Lie N)), SmL n (fun A : Field ℤ (Lie N) => ∑ β, PM b X t φ.1 β φ.2 *
      inner ℝ (lieBasis N γ) (vL (fineX b X) i.1 (φ.1, β) t (A i.1))) 0 l := fun γ n l =>
    YMFlow.Lib.Taylor.SmL_sum _ fun β _ => YMFlow.Lib.Taylor.SmL_mul (smC _ _ _) (sv γ β n l)
  have s3 : ∀ (n : ℕ) (l : List (Link ℤ × Lie N)), SmL n (fun A : Field ℤ (Lie N) => ∑ γ, RM b X t i.1 γ i.2 * ∑ β, PM b X t φ.1 β φ.2 *
      inner ℝ (lieBasis N γ) (vL (fineX b X) i.1 (φ.1, β) t (A i.1))) 0 l := fun n l =>
    YMFlow.Lib.Taylor.SmL_sum _ fun γ _ => YMFlow.Lib.Taylor.SmL_mul (smC _ _ _) (s2 γ n l)
  obtain ⟨δ₀, hδ, h⟩ := Metric.eventually_nhds_iff.1 (in_tilde X hb t i φ)
  rw [gaugeDDerivZ_eq]
  unfold dW
  rw [dD_rot (SmA.of_length fun l => s3 _ _) hδ (fun A hA => h (by rw [dist_zero_right]; exact hA i.1)) (fun r => (is r).1) fun r => (is r).2]
  refine Finset.sum_congr rfl fun δ _ => congrArg _ ?_
  rw [YMFlow.Lib.Taylor.dD_sum _ _ _ _ fun γ _ =>
    YMFlow.Lib.Taylor.SmL_mul (smC _ _ _) (s2 γ _ _)]
  refine Finset.sum_congr rfl fun γ _ => ?_
  rw [dD_cmul (s2 γ _ _), YMFlow.Lib.Taylor.dD_sum _ _ _ _ fun β _ =>
    YMFlow.Lib.Taylor.SmL_mul (smC _ _ _) (sv γ β _ _)]
  refine congrArg _ (Finset.sum_congr rfl fun β _ => ?_)
  rw [dD_cmul (sv γ β _ _), vDl, map_dL_ofFn']

end Tilde

end YMFlow.M3.Proofs.Graphs
