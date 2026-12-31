module

public import SigmaModel.Proofs.Stiff.InitialGrid.Pole
public import SigmaModel.Defs.Stiff.Input
public import SigmaModel.Defs.Drift.Map
import SigmaModel.Proofs.Compact.Quartic.Geometry
import SigmaModel.Proofs.Drift.Ward.Jets

/-!
# Chart derivatives at the pole keep the decay of the ambient jets

For CompactInitialGrid (P2:L2895, L2993). The graph chart acts site by site, so every term of the
chain rule reads a jet of the function at the same set of sites.
-/

public section

open SigmaModel.Compact SigmaModel.CompactQuartic SigmaModel.Stiff
open scoped Topology

namespace SigmaModel.CompactInitialGrid

variable {R d : ℕ} [NeZero R]

private theorem chart_smooth : ContDiffAt ℝ (⊤ : ℕ∞) (driftChart (d := d)) 0 := by
  rw [contDiffAt_piLp]
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · change ContDiffAt ℝ (⊤ : ℕ∞) (fun u : Amb d => Real.sqrt (1 - ‖u‖ ^ 2)) 0
    exact (contDiffAt_const.sub (contDiff_norm_sq ℝ).contDiffAt).sqrt (by simp)
  · change ContDiffAt ℝ (⊤ : ℕ∞) (fun u : Amb d => u j) 0
    exact (EuclideanSpace.proj j : Amb d →L[ℝ] ℝ).contDiff.contDiffAt

private theorem chart_zero : driftChart (0 : Amb d) = EuclideanSpace.single 0 (1 : ℝ) := by
  ext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp [driftChart]

/-- The pole of the graph chart. -/
private noncomputable def pole (d : ℕ) : Sph (d + 1) :=
  ⟨EuclideanSpace.single 0 (1 : ℝ), by simp⟩

private noncomputable def chartField (u : Site R R → Amb d) : Site R R → Amb (d + 1) :=
  fun x => driftChart (u x)

private theorem chartField_smooth :
    ContDiffAt ℝ (⊤ : ℕ∞) (chartField (R := R) (d := d)) 0 := by
  refine contDiffAt_pi.mpr fun x => ?_
  exact (show ContDiffAt ℝ (⊤ : ℕ∞) (driftChart (d := d))
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Site R R => Amb d) x) 0) from
    chart_smooth).comp 0
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Site R R => Amb d) x).contDiff.contDiffAt

omit [NeZero R] in
private theorem chartField_zero : chartField (0 : Site R R → Amb d) = aligned (pole d) :=
  funext fun _ => chart_zero

/-- One site of a derivative of the chart field. -/
private theorem chartField_deriv {k : ℕ} (v : Fin k → Site R R → Amb d) (x : Site R R) :
    iteratedFDeriv ℝ k (chartField (R := R) (d := d)) 0 v x =
      iteratedFDeriv ℝ k (driftChart (d := d)) 0 (fun i => v i x) := by
  let P : (Site R R → Amb d) →L[ℝ] Amb d := ContinuousLinearMap.proj x
  let P' : (Site R R → Amb (d + 1)) →L[ℝ] Amb (d + 1) := ContinuousLinearMap.proj x
  have hk : ((k : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := WithTop.coe_le_coe.mpr le_top
  have h1 := P'.iteratedFDeriv_comp_left (chartField_smooth (R := R) (d := d)) (i := k) hk
  have h2 := DriftWard.iterated_linear_precomp (j := k) P (f := driftChart (d := d)) (x := 0)
    (by
      rw [map_zero]
      exact chart_smooth.of_le hk)
  rw [map_zero] at h2
  have he : P' ∘ chartField = driftChart ∘ P := rfl
  rw [he, h2] at h1
  have := DFunLike.congr_fun h1 v
  exact this.symm

/-- The chart derivatives at the pole are linear in the function. -/
theorem poleJet_add_mul {τ : ℝ} (hτ : 0 < τ) {F G : Config (Site R R) (d + 1) → ℝ}
    (hF : ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension F) (ambientChart (chart τ)))
    (hG : ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension G) (ambientChart (chart τ)))
    (a : ℝ) {m : ℕ} (I : Fin m → Site R R) (w : Fin m → Amb d) :
    poleJet (m := m) (fun q => F q + a * G q) I w =
      poleJet (m := m) F I w + a * poleJet (m := m) G I w := by
  have hk : ((m : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := WithTop.coe_le_coe.mpr le_top
  have comp {H : Config (Site R R) (d + 1) → ℝ}
      (hH : ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension H) (ambientChart (chart τ))) :
      ContDiffAt ℝ m (normalizedExtension H ∘ chartField) (0 : Site R R → Amb d) := by
    refine ContDiffAt.of_le (ContDiffAt.comp 0 ?_ chartField_smooth) hk
    rw [chartField_zero]
    exact smooth_at_config hH (aligned_mem_chart (pole d) hτ)
  have he : normalizedExtension (fun q => F q + a * G q) =
      normalizedExtension F + a • normalizedExtension G := by
    funext p
    rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    unfold normalizedExtension
    split_ifs
    · rfl
    · simp
  change iteratedFDeriv ℝ m
      (normalizedExtension (fun q => F q + a * G q) ∘ chartField) 0
        (fun i => Pi.single (I i) (w i)) =
    iteratedFDeriv ℝ m (normalizedExtension F ∘ chartField) 0 (fun i => Pi.single (I i) (w i)) +
      a * iteratedFDeriv ℝ m (normalizedExtension G ∘ chartField) 0
        (fun i => Pi.single (I i) (w i))
  have hs : normalizedExtension (fun q => F q + a * G q) ∘ chartField (R := R) (d := d) =
      normalizedExtension F ∘ chartField + a • (normalizedExtension G ∘ chartField) := by
    rw [he]
    rfl
  have haG : ContDiffAt ℝ m (a • (normalizedExtension G ∘ chartField)) (0 : Site R R → Amb d) :=
    (comp hG).const_smul a
  rw [hs, iteratedFDeriv_add_apply (comp hF) haG, iteratedFDeriv_const_smul_apply (comp hG),
    add_apply, smul_apply, smul_eq_mul]

/-- The chart derivatives of order `m` at the pole are bounded by the ambient jets through order
`m` with the same decay. -/
theorem poleJet_bound (d m : ℕ) (hm : 1 ≤ m) :
    ∃ Γ : ℝ, 0 < Γ ∧ ∀ (R : ℕ) [NeZero R] (τ : ℝ) (F : Config (Site R R) (d + 1) → ℝ),
      0 < τ → ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension F) (ambientChart (chart τ)) →
      ∀ β v : ℝ, 0 ≤ β →
      (∀ q ∈ chart (R := R) τ, ∀ k, 1 ≤ k → k ≤ m → ∀ (I : Fin k → Site R R)
        (w : Fin k → Amb (d + 1)), (∀ j, ‖w j‖ ≤ 1) →
          |jet F q I w| ≤ β * Real.exp (-v * diameter I)) →
      ∀ (I : Fin m → Site R R) (w : Fin m → Amb d), (∀ j, ‖w j‖ ≤ 1) →
        |poleJet (m := m) F I w| ≤ Γ * β * Real.exp (-v * diameter I) := by
  classical
  let A : ℝ := 1 + ∑ k ∈ Finset.range (m + 1), ‖iteratedFDeriv ℝ k (driftChart (d := d)) 0‖
  have hA : 1 ≤ A := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  have hA0 : 0 < A := zero_lt_one.trans_le hA
  have hN : 0 < Fintype.card (OrderedFinpartition m) :=
    Fintype.card_pos_iff.mpr ⟨OrderedFinpartition.atomic m⟩
  refine ⟨Fintype.card (OrderedFinpartition m) * A ^ m,
    mul_pos (by exact_mod_cast hN) (pow_pos hA0 _), ?_⟩
  intro R _ τ F hτ hF β v hβ hjet I w hw
  let V : Fin m → Site R R → Amb d := fun i => Pi.single (I i) (w i)
  have hsm : ContDiffAt ℝ (⊤ : ℕ∞) (normalizedExtension F) (chartField (0 : Site R R → Amb d)) := by
    rw [chartField_zero]
    exact smooth_at_config hF (aligned_mem_chart (pole d) hτ)
  have hk : ((m : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := WithTop.coe_le_coe.mpr le_top
  have hcomp := iteratedFDeriv_comp (i := m) hsm chartField_smooth hk
  change |iteratedFDeriv ℝ m (normalizedExtension F ∘ chartField) 0 V| ≤ _
  rw [hcomp]
  change |(∑ c : OrderedFinpartition m, c.compAlongOrderedFinpartition
    (iteratedFDeriv ℝ c.length (normalizedExtension F) (chartField (0 : Site R R → Amb d)))
    (fun j => iteratedFDeriv ℝ (c.partSize j) (chartField (R := R) (d := d)) 0)) V| ≤ _
  rw [sum_apply, chartField_zero]
  have term (c : OrderedFinpartition m) : |c.compAlongOrderedFinpartition
      (iteratedFDeriv ℝ c.length (normalizedExtension F) (aligned (pole d)))
      (fun j => iteratedFDeriv ℝ (c.partSize j) (chartField (R := R) (d := d)) 0) V| ≤
      A ^ m * β * Real.exp (-v * diameter I) := by
    change |iteratedFDeriv ℝ c.length (normalizedExtension F) (aligned (pole d))
      (fun j => iteratedFDeriv ℝ (c.partSize j) (chartField (R := R) (d := d)) 0
        (V ∘ c.emb j))| ≤ _
    have hpos : 0 ≤ A ^ m * β * Real.exp (-v * diameter I) := by positivity
    by_cases hcon : ∀ j i, I (c.emb j i) = I (c.emb j ⟨0, c.partSize_pos j⟩)
    swap
    · push Not at hcon
      obtain ⟨j, i, hij⟩ := hcon
      have hzero : iteratedFDeriv ℝ (c.partSize j) (chartField (R := R) (d := d)) 0
          (V ∘ c.emb j) = 0 := by
        funext x
        rw [chartField_deriv, Pi.zero_apply]
        by_cases hx : x = I (c.emb j i)
        · refine ContinuousMultilinearMap.map_coord_zero _ ⟨0, c.partSize_pos j⟩ ?_
          change (Pi.single (I _) (w _) : Site R R → Amb d) x = 0
          exact Pi.single_eq_of_ne (fun h => hij (hx.symm.trans h)) _
        · refine ContinuousMultilinearMap.map_coord_zero _ i ?_
          change (Pi.single (I _) (w _) : Site R R → Amb d) x = 0
          exact Pi.single_eq_of_ne hx _
      rw [ContinuousMultilinearMap.map_coord_zero _ j hzero, abs_zero]
      exact hpos
    let y : Fin c.length → Site R R := fun j => I (c.emb j ⟨0, c.partSize_pos j⟩)
    let z : Fin c.length → Amb (d + 1) := fun j =>
      iteratedFDeriv ℝ (c.partSize j) (driftChart (d := d)) 0 (fun i => w (c.emb j i))
    have hblock (j : Fin c.length) :
        iteratedFDeriv ℝ (c.partSize j) (chartField (R := R) (d := d)) 0 (V ∘ c.emb j) =
          Pi.single (y j) (z j) := by
      funext x
      rw [chartField_deriv]
      by_cases hx : x = y j
      · subst hx
        rw [Pi.single_eq_same]
        congr 1
        funext i
        change (Pi.single (I (c.emb j i)) (w (c.emb j i)) : Site R R → Amb d) (y j) = _
        rw [hcon j i]
        exact Pi.single_eq_same _ _
      · rw [Pi.single_eq_of_ne hx]
        refine ContinuousMultilinearMap.map_coord_zero _ ⟨0, c.partSize_pos j⟩ ?_
        change (Pi.single (y j) (w _) : Site R R → Amb d) x = 0
        exact Pi.single_eq_of_ne hx _
    have hz (j : Fin c.length) : ‖A⁻¹ • z j‖ ≤ 1 := by
      have h1 : ‖z j‖ ≤ ‖iteratedFDeriv ℝ (c.partSize j) (driftChart (d := d)) 0‖ := by
        refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
        exact mul_le_of_le_one_right (norm_nonneg _)
          (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => hw _)
      have h2 : ‖iteratedFDeriv ℝ (c.partSize j) (driftChart (d := d)) 0‖ ≤ A := by
        have := Finset.single_le_sum
          (f := fun k => ‖iteratedFDeriv ℝ k (driftChart (d := d)) 0‖)
          (fun _ _ => norm_nonneg _)
          (Finset.mem_range.mpr (Nat.lt_succ_of_le (c.partSize_le j)))
        simp only [A]
        linarith
      rw [norm_smul, norm_inv, Real.norm_of_nonneg hA0.le, inv_mul_le_one₀ hA0]
      exact h1.trans h2
    have hsplit : (fun j => (Pi.single (y j) (z j) : Site R R → Amb (d + 1))) =
        fun j => A • (Pi.single (y j) (A⁻¹ • z j) : Site R R → Amb (d + 1)) := by
      funext j
      rw [← Pi.single_smul, smul_inv_smul₀ hA0.ne']
    have hdiam : diameter I ≤ diameter y := by
      refine diameter_le I fun a b => ?_
      have cover (a : Fin m) : ∃ j, I a = y j := by
        obtain ⟨j, i, hi⟩ := c.cover a
        exact ⟨j, by rw [← hi]; exact hcon j i⟩
      obtain ⟨j, hj⟩ := cover a
      obtain ⟨k, hk⟩ := cover b
      rw [hj, hk]
      exact dist_le_diameter y j k
    simp only [hblock]
    rw [hsplit, ContinuousMultilinearMap.map_smul_univ, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, abs_mul, abs_of_nonneg (pow_nonneg hA0.le _)]
    have hj := hjet (fun _ => pole d) (aligned_mem_chart (pole d) hτ) c.length
      (c.length_pos (by omega)) c.length_le y (fun j => A⁻¹ • z j) hz
    have hv0 : Real.exp (-v * diameter y) ≤ Real.exp (-v * diameter I) ∨ v < 0 := by
      rcases le_or_gt 0 v with hv | hv
      · left
        have : (diameter I : ℝ) ≤ diameter y := by exact_mod_cast hdiam
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left this (by linarith))
      · exact Or.inr hv
    have hsame : diameter y = diameter I :=
      le_antisymm (diameter_le y fun a b => dist_le_diameter I _ _) hdiam
    rw [hsame] at hj
    rw [mul_assoc]
    exact mul_le_mul (pow_le_pow_right₀ hA c.length_le) hj (abs_nonneg _)
      (pow_nonneg hA0.le _)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ _ fun c _ => term c).trans_eq ?_
  rw [Finset.card_univ, nsmul_eq_mul]
  ring

end SigmaModel.CompactInitialGrid
