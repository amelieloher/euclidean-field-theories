module

public import KPZ.Proofs.Sec05.Contacts.HeatInitial
public import KPZ.Proofs.Sec05.Contacts.Comparison
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# Interior lower bound for free heat supersolutions

The product of cut off Gaussians supplies a comparison subsolution from
continuous interior data. On the smaller product and on the time interval
in the proof of Lemma 5.7, each factor has a uniform positive lower bound.
-/

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set
open scoped Topology

namespace KPZ.Contacts

variable {J : Type*} [Fintype J] [DecidableEq J]

private theorem uniform_factor (C : ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∀ α ∈ Icc (1 / 4 : ℝ) 1, ∀ t ∈ Icc (1 / 2 : ℝ) (3 / 4),
      ∀ x : Plane, ‖x‖ ≤ 1 / 2 → ∀ y : Plane, ‖y‖ ≤ 9 / 16 →
        c ≤ contactHeatFactor α C t x y := by
  let K := Icc (1 / 4 : ℝ) 1 ×ˢ (Icc (1 / 2 : ℝ) (3 / 4) ×ˢ
    (closedBall (0 : Plane) (1 / 2) ×ˢ closedBall (0 : Plane) (9 / 16)))
  let F (p : ℝ × ℝ × Plane × Plane) := contactHeatFactor p.1 C p.2.1 p.2.2.1 p.2.2.2
  have hc : IsCompact K := isCompact_Icc.prod (isCompact_Icc.prod
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)))
  have hp (p : ℝ × ℝ × Plane × Plane) (h : p ∈ K) : 0 < p.1 ∧ 0 < p.2.1 :=
    ⟨(by norm_num : (0 : ℝ) < 1 / 4).trans_le h.1.1,
      (by norm_num : (0 : ℝ) < 1 / 2).trans_le h.2.1.1⟩
  have hF : ContinuousOn F K := by
    unfold F contactHeatFactor heatKernel
    apply (by fun_prop : ContinuousOn (fun p : ℝ × ℝ × Plane × Plane =>
      Real.exp (-(p.1 * C) * p.2.1)) K).mul
    apply (contactHeatCutoff_smooth.continuous.comp
      (continuous_fst.comp (continuous_snd.comp continuous_snd))).continuousOn.mul
    refine ((by fun_prop : ContinuousOn (fun p : ℝ × ℝ × Plane × Plane =>
      2 * Real.pi * (2 * p.1 * p.2.1)) K).inv₀ ?_).mul
      (Real.continuous_exp.comp_continuousOn ((by fun_prop : ContinuousOn
        (fun p : ℝ × ℝ × Plane × Plane => -‖p.2.2.1 - p.2.2.2‖ ^ 2) K).div₀
          (by fun_prop) ?_))
    all_goals
      intro p h
      obtain ⟨h₁, h₂⟩ := hp p h
      positivity
  have hne : K.Nonempty := by
    refine ⟨(1 / 2, 1 / 2, 0, 0), ⟨⟨by norm_num, by norm_num⟩, ⟨le_rfl, by norm_num⟩, ?_, ?_⟩⟩
    all_goals norm_num [mem_closedBall]
  obtain ⟨m, hm, hmin⟩ := hc.exists_isMinOn hne hF
  have hP : 0 < F m := by
    obtain ⟨h₁, h₂⟩ := hp m hm
    have hx := mem_closedBall_zero_iff.mp hm.2.2.1
    unfold F contactHeatFactor heatKernel
    rw [contactHeatCutoff_eq_one (hx.trans (by norm_num)), one_mul]
    positivity
  refine ⟨F m, hP, fun α ha t ht x hx y hy => ?_⟩
  exact hmin (show (α, t, x, y) ∈ K from
    ⟨ha, ht, mem_closedBall_zero_iff.mpr hx, mem_closedBall_zero_iff.mpr hy⟩)

private theorem convolved_le {α : J → ℝ} (hα₀ : ∀ j, 0 < α j)
    {C : ℝ} (hC : ∀ x : Plane, ‖x‖ < 3 / 4 → -C * contactHeatCutoff x ≤ Δ contactHeatCutoff x)
    {V : ℝ × (J → Plane) → ℝ}
    (hVc : ContinuousOn V (Icc 0 (3 / 4) ×ˢ contactPiClosed (3 / 4)))
    (hVn : ∀ q ∈ Icc 0 (3 / 4) ×ˢ contactPiClosed (3 / 4), 0 ≤ V q)
    (hVs : ∀ t ∈ Ioo 0 (3 / 4), ContDiffOn ℝ 2 (fun x => V (t, x)) (contactPiOpen (3 / 4)))
    (hVt : ∀ t ∈ Ioo 0 (3 / 4), ∀ x ∈ contactPiOpen (3 / 4), ∃ D : ℝ,
      HasDerivAt (fun s => V (s, x)) D t ∧ contactPiDiffusion α (fun y => V (t, y)) x ≤ D)
    {g : (J → Plane) → ℝ} (hg : Continuous g)
    (hgs : ∀ y ∉ contactPiClosed (9 / 16), g y = 0) (hgn : ∀ y, 0 ≤ g y)
    (hgV : ∀ y ∈ contactPiClosed (3 / 4), g y ≤ V (0, y))
    {t : ℝ} (ht : t ∈ Ioc 0 (3 / 4)) {x : J → Plane} (hx : x ∈ contactPiClosed (3 / 4)) :
    contactHeatConvolution α C (contactPiClosed (9 / 16)) g (t, x) ≤ V (t, x) := by
  let K := contactPiClosed (J := J) (9 / 16)
  have hK : IsCompact K := contactPiClosed_compact _
  let W (p : ℝ × (J → Plane)) := if 0 < p.1 then contactHeatConvolution α C K g p
    else (∏ j, contactHeatCutoff (p.2 j)) * g p.2
  have hWc : ContinuousOn W (Icc 0 (3 / 4) ×ˢ contactPiClosed (3 / 4)) :=
    (contactHeatConvolution_withInitial_continuous hα₀ C hK hg hgs).mono
      (prod_mono (fun _ ht => ht.1) (subset_univ _))
  have hs t (ht : 0 < t) (x : J → Plane) :
      ContDiffAt ℝ 2 (fun y => contactHeatConvolution α C K g (t, y)) x := by
    have ho : IsOpen (Ioi (0 : ℝ) ×ˢ (univ : Set (J → Plane))) := isOpen_Ioi.prod isOpen_univ
    have hx : (t, x) ∈ Ioi (0 : ℝ) ×ˢ (univ : Set (J → Plane)) := ⟨ht, mem_univ _⟩
    have hc' := (contactHeatConvolution_contDiffOn hα₀ C hK hg.continuousOn).contDiffAt (ho.mem_nhds hx)
    exact hc'.comp x (by fun_prop : ContDiffAt ℝ 2 (fun y : J → Plane => (t, y)) x)
  have hcompare : ∀ p ∈ Icc 0 (3 / 4) ×ˢ contactPiClosed (3 / 4), W p - V p ≤ 0 := by
    refine contact_pi_comparison (fun j => (hα₀ j).le) (fun _ _ _ => 0)
      (hWc.sub hVc) ?_ ?_ ?_ ?_
    · intro x hx
      have hphi : (∏ j, contactHeatCutoff (x j)) ≤ 1 := by
        exact Finset.prod_le_one₀ (fun j _ => contactHeatCutoff_nonneg _) fun j _ =>
          contactHeatCutoff_le_one (contactPiClosed_mem.mp hx j)
      change W (0, x) - V (0, x) ≤ 0
      change (if (0 : ℝ) < 0 then _ else _) - _ ≤ 0
      rw [ite_eq_right (not_lt_of_ge le_rfl)]
      exact sub_nonpos.mpr ((mul_le_of_le_one_left (hgn x) hphi).trans (hgV x hx))
    · intro t ht x hx hxi
      have he : ∃ j, ‖x j‖ = 3 / 4 := by
        by_contra! h
        exact hxi (contactPiOpen_mem.mpr fun j => lt_of_le_of_ne (contactPiClosed_mem.mp hx j) (h j))
      obtain ⟨j, hj⟩ := he
      have hW : W (t, x) = 0 := by
        unfold W
        split
        · unfold contactHeatConvolution
          simp only [contactHeatProduct_zero_of_wall _ _ _ _ _ hj, zero_mul, integral_zero]
        · rw [Finset.prod_eq_zero (Finset.mem_univ j) (contactHeatCutoff_eq_zero hj), zero_mul]
      exact sub_nonpos.mpr (hW ▸ hVn (t, x) ⟨ht, hx⟩)
    · intro t ht
      apply ContDiffOn.sub _ (hVs t ht)
      intro x _
      exact (by simpa only [W, ite_eq_left ht.1] using hs t ht.1 x :
        ContDiffAt ℝ 2 (fun y => W (t, y)) x).contDiffWithinAt
    · intro t ht x hx
      obtain ⟨dV, hVd, hj⟩ := hVt t ht x hx
      obtain ⟨dW, hWd, hWb⟩ := contactHeatConvolution_subsolution hα₀ hC hK
        (fun _ h => contactPiClosed_mem.mp h) hg.continuousOn (fun y _ => hgn y)
        ht.1 x (contactPiOpen_mem.mp hx)
      have hd : HasDerivAt (fun s => W (s, x)) dW t := by
        apply hWd.congr_of_eventuallyEq
        filter_upwards [Ioi_mem_nhds ht.1] with s hst
        change 0 < s at hst
        simp only [W, ite_eq_left hst]
      refine ⟨dW - dV, ?_, ?_⟩
      · change HasDerivAt ((fun s => W (s, x)) - (fun s => V (s, x))) _ t
        exact hd.sub hVd
      · have hcd := (hVs t ht).contDiffAt ((contactPiOpen_isOpen _).mem_nhds hx)
        have hw : (fun y => W (t, y)) = fun y => contactHeatConvolution α C K g (t, y) := by
          funext y
          simp only [W, ite_eq_left ht.1]
        rw [contactPiDiffusion_sub α (by rw [hw]; exact hs _ ht.1 _) hcd,
          hw, contactPiDrift]
        simp only [inner_zero_left, Finset.sum_const_zero, add_zero]
        exact sub_le_sub hWb hj
  have hh := sub_nonpos.mp (hcompare (t, x) ⟨⟨ht.1.le, ht.2⟩, hx⟩)
  simpa only [W, ite_eq_left ht.1] using hh

/-- Uniform propagation from nonnegative continuous data supported in the interior
of a product of disks. Time is measured from the initial slice. -/
public theorem contact_free_heat_lower :
    ∃ c : ℝ, 0 < c ∧
      ∀ α : J → ℝ, (∀ j, α j ∈ Icc (1 / 4 : ℝ) 1) →
      ∀ V : ℝ × (J → Plane) → ℝ,
      ContinuousOn V (Icc 0 (3 / 4) ×ˢ contactPiClosed (3 / 4)) →
      (∀ q ∈ Icc 0 (3 / 4) ×ˢ contactPiClosed (3 / 4), 0 ≤ V q) →
      (∀ t ∈ Ioo 0 (3 / 4), ContDiffOn ℝ 2 (fun x => V (t, x)) (contactPiOpen (3 / 4))) →
      (∀ t ∈ Ioo 0 (3 / 4), ∀ x ∈ contactPiOpen (3 / 4), ∃ D : ℝ,
        HasDerivAt (fun s => V (s, x)) D t ∧ contactPiDiffusion α (fun y => V (t, y)) x ≤ D) →
      ∀ g : (J → Plane) → ℝ, Continuous g →
      (∀ y ∉ contactPiClosed (9 / 16), g y = 0) →
      (∀ y, 0 ≤ g y) →
      (∀ y ∈ contactPiClosed (3 / 4), g y ≤ V (0, y)) →
      ∀ t ∈ Icc (1 / 2 : ℝ) (3 / 4), ∀ x ∈ contactPiClosed (1 / 2),
        c * (∫ y in contactPiClosed (9 / 16), g y) ≤ V (t, x) := by
  obtain ⟨C, _, hC⟩ := contactHeatCutoff_laplacian_bound
  obtain ⟨c, hc, hfac⟩ := uniform_factor C
  refine ⟨c ^ Fintype.card J, pow_pos hc _, ?_⟩
  intro α hα V hVc hVn hVs hVt g hg hgs hgn hgV t ht x hx
  have ht' : 0 < t := (by norm_num : (0 : ℝ) < 1 / 2).trans_le ht.1
  have hx' : x ∈ contactPiClosed (3 / 4) := contactPiClosed_mem.mpr fun j =>
    (contactPiClosed_mem.mp hx j).trans (by norm_num)
  have hb := convolved_le (fun j => (by norm_num : (0 : ℝ) < 1 / 4).trans_le (hα j).1)
    hC hVc hVn hVs hVt hg hgs hgn hgV ⟨ht', ht.2⟩ hx'
  let K := contactPiClosed (J := J) (9 / 16)
  have hK : IsCompact K := contactPiClosed_compact _
  have hα₀ (j : J) : 0 < α j := (by norm_num : (0 : ℝ) < 1 / 4).trans_le (hα j).1
  refine (?_ : c ^ Fintype.card J * (∫ y in K, g y) ≤ contactHeatConvolution α C K g (t, x)).trans hb
  unfold contactHeatConvolution
  rw [← integral_const_mul]
  have hi : ContinuousOn (fun y => contactHeatProduct α C t x y) K := by
    let F (y : J → Plane) : (ℝ × (J → Plane)) × (J → Plane) := ((t, x), y)
    have hF : Continuous F := continuous_const.prodMk continuous_id
    exact (contactHeatProduct_contDiffOn hα₀ C).continuousOn.comp
      hF.continuousOn (fun _ _ => ⟨⟨ht', mem_univ _⟩, mem_univ _⟩)
  apply integral_mono_ae (hg.continuousOn.integrableOn_compact hK |>.const_mul _)
    ((hi.mul hg.continuousOn).integrableOn_compact hK)
  filter_upwards [ae_restrict_mem hK.measurableSet] with y hy
  apply mul_le_mul_of_nonneg_right _ (hgn y)
  rw [← Finset.card_univ, ← Finset.prod_const]
  exact Finset.prod_le_prod₀ (fun _ _ => hc.le) fun j _ =>
    hfac _ (hα j) t ht (x j) (contactPiClosed_mem.mp hx j) (y j) (contactPiClosed_mem.mp hy j)

end KPZ.Contacts
