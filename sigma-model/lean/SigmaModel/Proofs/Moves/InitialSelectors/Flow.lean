module

public import SigmaModel.Proofs.Moves.InitialSelectors.MixtureSitewise
public import SigmaModel.Proofs.Moves.InitialSelectors.MixtureGeometry
public import SigmaModel.Proofs.Moves.Flow.Projected
public import SigmaModel.Proofs.Moves.PairTrace.Flow
public import SigmaModel.Statements.Moves.Trace

/-!
# The projected flows of the first stage as a site family and the local energy derivatives
(P2:L1541–1547, L1586–1598)

The flow with cutoff `η` moves the spin at `x` by the projected flow for the time `η x t`. Its
first and second derivatives of the energy `𝒱/β` are explicit sums over the adjacent pairs
near the centre of the cutoff, which is how the selection weights read the field.
-/

public section

open MeasureTheory SigmaModel.Compact Set

namespace SigmaModel.MovesInitialSelectors

open SigmaModel.MovesMixture SigmaModel.PairTrace

variable {n : ℕ}

/-! ### One spin -/

theorem projectedFlow_scale (η t : ℝ) (z q : Sph n) :
    projectedFlow η t z q = projectedFlow 1 (η * t) z q := by
  simp [projectedFlow]

theorem exists_flowSphere (hn : 3 ≤ n) (a : ℝ) (z : Sph n) :
    ∃ f : Sph n ≃ Sph n, (∀ q, (f q : Amb n) = projectedFlow 1 a z q) ∧
      ∀ q, (f.symm q : Amb n) = projectedFlow 1 (-a) z q := by
  obtain ⟨f, h1, h2, -⟩ := CompactProjectedFlow.proof n hn 1 a z
  exact ⟨f, h1, h2⟩

/-- The projected flow for the time `a` as a map of the sphere. -/
noncomputable def flowSphere (hn : 3 ≤ n) (a : ℝ) (z : Sph n) : Sph n ≃ Sph n :=
  (exists_flowSphere hn a z).choose

theorem flowSphere_coe (hn : 3 ≤ n) (a : ℝ) (z q : Sph n) :
    (flowSphere hn a z q : Amb n) = projectedFlow 1 a z q :=
  (exists_flowSphere hn a z).choose_spec.1 q

theorem flowSphere_symm (hn : 3 ≤ n) (a : ℝ) (z : Sph n) :
    (flowSphere hn a z).symm = flowSphere hn (-a) z := by
  refine Equiv.ext fun q => Subtype.ext ?_
  rw [flowSphere_coe]
  exact (exists_flowSphere hn a z).choose_spec.2 q

theorem flowSphere_zero (hn : 3 ≤ n) (z : Sph n) : flowSphere hn 0 z = Equiv.refl _ := by
  refine Equiv.ext fun q => Subtype.ext ?_
  rw [flowSphere_coe]
  exact projectedFlow_zero 1 z q

theorem flow_den_pos (a : ℝ) (z q : Sph n) :
    0 < Real.cosh a + inner ℝ (z : Amb n) (q : Amb n) * Real.sinh a := by
  have hc : |inner ℝ (z : Amb n) (q : Amb n)| ≤ 1 := by
    simpa using abs_real_inner_le_norm (z : Amb n) (q : Amb n)
  have h : |Real.sinh a| < Real.cosh a := by
    rw [abs_lt]
    refine ⟨?_, Real.sinh_lt_cosh a⟩
    have := Real.sinh_lt_cosh (-a)
    rw [Real.sinh_neg, Real.cosh_neg] at this
    linarith
  have h' : |inner ℝ (z : Amb n) (q : Amb n) * Real.sinh a| ≤ |Real.sinh a| := by
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) hc
  linarith [neg_abs_le (inner ℝ (z : Amb n) (q : Amb n) * Real.sinh a)]

/-- The flow is continuous in time, direction and spin. -/
theorem continuous_flowSphere (hn : 3 ≤ n) {α : Type*} [TopologicalSpace α] {a : α → ℝ}
    {z q : α → Sph n} (ha : Continuous a) (hz : Continuous z) (hq : Continuous q) :
    Continuous fun x => flowSphere hn (a x) (z x) (q x) := by
  refine Continuous.subtype_mk ?_ (fun x => (flowSphere hn (a x) (z x) (q x)).2) |>.congr
    fun x => rfl
  have h : Continuous fun x => projectedFlow 1 (a x) (z x) (q x) := by
    have hz' : Continuous fun x => (z x : Amb n) := continuous_subtype_val.comp hz
    have hq' : Continuous fun x => (q x : Amb n) := continuous_subtype_val.comp hq
    have hc : Continuous fun x => inner ℝ (z x : Amb n) (q x : Amb n) := hz'.inner hq'
    have hC : Continuous fun x => Real.cosh (a x) := Real.continuous_cosh.comp ha
    have hS : Continuous fun x => Real.sinh (a x) := Real.continuous_sinh.comp ha
    simp only [projectedFlow, one_mul]
    exact ((hC.add (hc.mul hS)).inv₀ fun x => (flow_den_pos (a x) (z x) (q x)).ne').smul
      ((hq'.sub (hc.smul hz')).add (((hc.mul hC).add hS).smul hz'))
  exact h.congr fun x => (flowSphere_coe hn _ _ _).symm

theorem flowSphere_rot (hn : 3 ≤ n) (o : Amb n ≃ₗᵢ[ℝ] Amb n) (a : ℝ) (z q : Sph n) :
    flowSphere hn a (rotSpin o z) (rotSpin o q) = rotSpin o (flowSphere hn a z q) := by
  apply Subtype.ext
  rw [flowSphere_coe]
  change _ = o (flowSphere hn a z q : Amb n)
  rw [flowSphere_coe]
  simp only [projectedFlow, rotSpin, o.inner_map_map, map_smul, map_add, map_sub]

/-! ### The family of flows -/

/-- The map with parameter `(a, z)` is the flow for the time `a` in the direction `z`. -/
noncomputable def flowFamily (hn : 3 ≤ n) (t₀ : ℝ) : SiteFamily (ℝ × Amb n) n where
  g p := if h : ‖p.2‖ = 1 then flowSphere hn p.1 ⟨p.2, mem_sphere_zero_iff_norm.mpr h⟩
    else Equiv.refl _
  G x := (Real.cosh x.1.1 + inner ℝ x.1.2 (‖x.2‖⁻¹ • x.2) * Real.sinh x.1.1)⁻¹ •
    (‖x.2‖⁻¹ • x.2 - inner ℝ x.1.2 (‖x.2‖⁻¹ • x.2) • x.1.2 +
      (inner ℝ x.1.2 (‖x.2‖⁻¹ • x.2) * Real.cosh x.1.1 + Real.sinh x.1.1) • x.1.2)
  V := {x | x.2 ≠ 0 ∧
    Real.cosh x.1.1 + inner ℝ x.1.2 (‖x.2‖⁻¹ • x.2) * Real.sinh x.1.1 ≠ 0}
  K := Icc (-t₀) t₀ ×ˢ Metric.sphere 0 1
  isOpen_V := by
    have hU : IsOpen {x : (ℝ × Amb n) × Amb n | x.2 ≠ 0} :=
      isOpen_ne_fun continuous_snd continuous_const
    refine ContinuousOn.isOpen_inter_preimage
      (f := fun x : (ℝ × Amb n) × Amb n =>
        Real.cosh x.1.1 + inner ℝ x.1.2 (‖x.2‖⁻¹ • x.2) * Real.sinh x.1.1)
      (t := {r : ℝ | r ≠ 0}) ?_ hU isOpen_ne
    have h1 : ContinuousOn (fun x : (ℝ × Amb n) × Amb n => ‖x.2‖⁻¹ • x.2)
        {x | x.2 ≠ 0} :=
      (continuous_snd.norm.continuousOn.inv₀ fun x hx => norm_ne_zero_iff.mpr hx).smul
        continuous_snd.continuousOn
    exact (Real.continuous_cosh.comp (continuous_fst.comp continuous_fst)).continuousOn.add
      (((continuous_snd.comp continuous_fst).continuousOn.inner h1).mul
        (Real.continuous_sinh.comp (continuous_fst.comp continuous_fst)).continuousOn)
  smooth := by
    intro x hx
    apply ContDiffAt.contDiffWithinAt
    have h2 : ContDiffAt ℝ (⊤ : ℕ∞) (fun x : (ℝ × Amb n) × Amb n => x.2) x :=
      contDiff_snd.contDiffAt
    have hz : ContDiffAt ℝ (⊤ : ℕ∞) (fun x : (ℝ × Amb n) × Amb n => x.1.2) x :=
      (contDiff_snd.comp contDiff_fst).contDiffAt
    have ha : ContDiffAt ℝ (⊤ : ℕ∞) (fun x : (ℝ × Amb n) × Amb n => x.1.1) x :=
      (contDiff_fst.comp contDiff_fst).contDiffAt
    have hw : ContDiffAt ℝ (⊤ : ℕ∞) (fun x : (ℝ × Amb n) × Amb n => ‖x.2‖⁻¹ • x.2) x :=
      ((h2.norm ℝ hx.1).inv (norm_ne_zero_iff.mpr hx.1)).smul h2
    have hc := hz.inner ℝ hw
    have hC : ContDiffAt ℝ (⊤ : ℕ∞) (fun x : (ℝ × Amb n) × Amb n => Real.cosh x.1.1) x :=
      Real.contDiff_cosh.contDiffAt.comp x ha
    have hS : ContDiffAt ℝ (⊤ : ℕ∞) (fun x : (ℝ × Amb n) × Amb n => Real.sinh x.1.1) x :=
      Real.contDiff_sinh.contDiffAt.comp x ha
    exact ((hC.add (hc.mul hS)).inv hx.2).smul
      ((hw.sub (hc.smul hz)).add (((hc.mul hC).add hS).smul hz))
  compact := isCompact_Icc.prod (isCompact_sphere _ _)
  spec p hp u hu := by
    have hz : ‖p.2‖ = 1 := mem_sphere_zero_iff_norm.mp hp.2
    refine ⟨⟨hu, ?_⟩, ?_⟩
    · exact (flow_den_pos p.1 ⟨p.2, hp.2⟩ (unitSpin u hu)).ne'
    · rw [dite_eq_left hz, flowSphere_coe]
      simp only [projectedFlow, one_mul]
      rfl
  inverse p hp := by
    have hz : ‖p.2‖ = 1 := mem_sphere_zero_iff_norm.mp hp.2
    refine ⟨(-p.1, p.2), ⟨⟨neg_le_neg hp.1.2, ?_⟩, hp.2⟩, ?_⟩
    · have := neg_le_neg hp.1.1
      rwa [neg_neg] at this
    · rw [dite_eq_left hz, dite_eq_left hz, flowSphere_symm]

theorem flowFamily_g (hn : 3 ≤ n) (t₀ a : ℝ) (z : Sph n) :
    (flowFamily hn t₀).g (a, (z : Amb n)) = flowSphere hn a z := by
  have hz : ‖(z : Amb n)‖ = 1 := norm_eq_of_mem_sphere z
  exact dite_eq_left hz

theorem flowFamily_mem (hn : 3 ≤ n) {t₀ a : ℝ} (ha : |a| ≤ t₀) (z : Sph n) :
    (a, (z : Amb n)) ∈ (flowFamily hn t₀).K :=
  ⟨abs_le.mp ha, z.2⟩

/-! ### The cutoff -/

variable {R : ℕ} [NeZero R]

omit [NeZero R] in
theorem cutoff_nonneg (y : Site R R) (k : ℕ) (x : Site R R) : 0 ≤ logMoveCutoff y k x :=
  le_max_left _ _

omit [NeZero R] in
theorem cutoff_le_one (y : Site R R) (k : ℕ) (x : Site R R) : logMoveCutoff y k x ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

omit [NeZero R] in
theorem cutoff_mem (y : Site R R) (k : ℕ) (x : Site R R) :
    logMoveCutoff y k x ∈ Icc (0 : ℝ) 1 :=
  ⟨cutoff_nonneg y k x, cutoff_le_one y k x⟩

omit [NeZero R] in
theorem cutoff_eq_zero {y x : Site R R} {k : ℕ} (hk : 2 ≤ k) (h : k ≤ siteMaxDist x y) :
    logMoveCutoff y k x = 0 := by
  have hk0 : (0 : ℝ) < Real.log k := Real.log_pos (by exact_mod_cast (show 1 < k by omega))
  have h1 : Real.log k ≤ Real.log (max 1 (siteMaxDist x y) : ℕ) :=
    Real.log_le_log (by exact_mod_cast (show 0 < k by omega))
      (by exact_mod_cast h.trans (le_max_right _ _))
  have h2 : 1 - Real.log (max 1 (siteMaxDist x y) : ℕ) / Real.log k ≤ 0 := by
    rw [sub_nonpos, one_le_div hk0]
    exact h1
  exact max_eq_left ((min_le_right _ _).trans h2)

omit [NeZero R] in
theorem cutoff_congr {R' : ℕ} [NeZero R'] {y x : Site R R} {y' x' : Site R' R'} {k : ℕ}
    (h : siteMaxDist x y = siteMaxDist x' y') :
    logMoveCutoff y k x = logMoveCutoff y' k x' := by
  unfold logMoveCutoff
  rw [h]

/-! ### Adjacent pairs -/

theorem one_valMinAbs (hR : 3 ≤ R) : ((1 : ZMod R)).valMinAbs = 1 := by
  have h := valMinAbs_cast_of_small (R := R) (a := 1) (by simp; omega)
  simpa using h

theorem natAbs_eq_one (hR : 3 ≤ R) {d : ZMod R} : d.valMinAbs.natAbs = 1 ↔ d = 1 ∨ d = -1 := by
  constructor
  · intro h
    rcases Int.natAbs_eq d.valMinAbs with h1 | h1 <;> rw [h] at h1
    · left
      have := congrArg (fun z : ℤ => (z : ZMod R)) h1
      simpa using this
    · right
      have := congrArg (fun z : ℤ => (z : ZMod R)) h1
      simpa using this
  · rintro (rfl | rfl)
    · simp [one_valMinAbs hR]
    · rw [ZMod.natAbs_valMinAbs_neg, one_valMinAbs hR]
      rfl

omit [NeZero R] in
theorem two_ne_zero_of_three_le (hR : 3 ≤ R) : (1 : ZMod R) ≠ -1 := by
  intro h
  have h2 : ((2 : ℕ) : ZMod R) = 0 := by
    push_cast
    linear_combination h
  have := Nat.le_of_dvd two_pos ((ZMod.natCast_eq_zero_iff _ _).mp h2)
  omega

theorem adjacent_eq (hR : 3 ≤ R) (x : Site R R) :
    (Finset.univ.filter fun x' => siteDist x x' = 1) =
      {x + step R R 0, x + step R R 1, x - step R R 0, x - step R R 1} := by
  ext x'
  rw [Finset.mem_filter, siteDist_comm']
  have h0 : ∀ d : ZMod R, d.valMinAbs.natAbs = 0 ↔ d = 0 := fun d => by
    rw [Int.natAbs_eq_zero, ZMod.valMinAbs_eq_zero]
  have hs : siteDist x' x = 1 ↔
      (x'.1 - x.1 = 0 ∧ (x'.2 - x.2 = 1 ∨ x'.2 - x.2 = -1)) ∨
      ((x'.1 - x.1 = 1 ∨ x'.1 - x.1 = -1) ∧ x'.2 - x.2 = 0) := by
    unfold siteDist
    rw [← natAbs_eq_one hR, ← natAbs_eq_one hR, ← h0, ← h0]
    omega
  have e : ∀ v : Site R R, x' = x + v ↔ x'.1 - x.1 = v.1 ∧ x'.2 - x.2 = v.2 := fun v => by
    rw [Prod.ext_iff, sub_eq_iff_eq_add', sub_eq_iff_eq_add']
    rfl
  have e' : ∀ v : Site R R, x' = x - v ↔ x'.1 - x.1 = -v.1 ∧ x'.2 - x.2 = -v.2 := fun v => by
    rw [sub_eq_add_neg, e]
    rfl
  simp only [Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton, hs, e, e', step,
    Matrix.cons_val_zero, Matrix.cons_val_one, neg_zero]
  tauto

theorem sum_adjacent (hR : 3 ≤ R) (f : Site R R → Site R R → ℝ) :
    (∑ x, ∑ x', if siteDist x x' = 1 then f x x' else 0) =
      ∑ e : Bond R, (f e.1 e.tip + f e.tip e.1) := by
  have h1 : (1 : ZMod R) ≠ 0 := by
    have : Fact (1 < R) := ⟨by omega⟩
    exact one_ne_zero
  have h2 := two_ne_zero_of_three_le hR
  have hx : ∀ x : Site R R, (∑ x', if siteDist x x' = 1 then f x x' else 0) =
      (f x (x + step R R 0) + f x (x - step R R 0)) +
      (f x (x + step R R 1) + f x (x - step R R 1)) := by
    intro x
    rw [← Finset.sum_filter, adjacent_eq hR]
    rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_pair]
    · ring
    · intro h
      have := congrArg Prod.snd (sub_right_injective h)
      simp [step, h1.symm] at this
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      constructor <;> intro h <;> rw [sub_eq_add_neg] at h <;>
        have h' := add_left_cancel h
      · have := congrArg Prod.fst h'
        simp [step] at this
        exact h1 this
      · have := congrArg Prod.snd h'
        simp [step] at this
        exact h2 this
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
      · have := congrArg Prod.fst (add_left_cancel h)
        simp [step] at this
        exact h1 this
      · rw [sub_eq_add_neg] at h
        have := congrArg Prod.fst (add_left_cancel h)
        simp [step] at this
        exact h2 this
      · rw [sub_eq_add_neg] at h
        have := congrArg Prod.fst (add_left_cancel h)
        simp [step] at this
        exact h1 this
  have hr : ∀ i : Fin 2, (∑ x, f x (x - step R R i)) = ∑ x, f (x + step R R i) x := by
    intro i
    refine (Equiv.sum_comp (Equiv.addRight (step R R i))
      fun x => f x (x - step R R i)).symm.trans (Finset.sum_congr rfl fun x _ => ?_)
    simp
  have hb : (∑ e : Bond R, (f e.1 e.tip + f e.tip e.1)) =
      ∑ x : Site R R, ∑ i : Fin 2,
        (f x (x + step R R i) + f (x + step R R i) x) :=
    Fintype.sum_prod_type (f := fun e : Bond R => f e.1 e.tip + f e.tip e.1)
  rw [hb]
  simp only [hx, Fin.sum_univ_two, Finset.sum_add_distrib]
  rw [hr 0, hr 1]
  ring

/-! ### The energy along the flow -/

/-- The first derivative of one bond energy. -/
@[expose] noncomputable def pairF (a b : ℝ) (z u v : Amb n) : ℝ :=
  (a * inner ℝ u v - b) * inner ℝ z u + (b * inner ℝ u v - a) * inner ℝ z v

/-- The second derivative of one bond energy. -/
@[expose] noncomputable def pairS (a b : ℝ) (z u v : Amb n) : ℝ :=
  (a * inner ℝ u v - b) * a * (1 - inner ℝ z u ^ 2) +
    (b * inner ℝ u v - a) * b * (1 - inner ℝ z v ^ 2) -
    (a * inner ℝ z u + b * inner ℝ z v) * pairF a b z u v

theorem pairF_swap (a b : ℝ) (z u v : Amb n) : pairF a b z u v = pairF b a z v u := by
  unfold pairF
  rw [real_inner_comm v u]
  ring

theorem pairS_swap (a b : ℝ) (z u v : Amb n) : pairS a b z u v = pairS b a z v u := by
  unfold pairS
  rw [← pairF_swap a b]
  unfold pairF
  rw [real_inner_comm v u]
  ring

theorem pairF_zero (z u v : Amb n) : pairF 0 0 z u v = 0 := by simp [pairF]

theorem pairS_zero (z u v : Amb n) : pairS 0 0 z u v = 0 := by simp [pairS]

/-- The adjacent pairs which meet the support of the cutoff. -/
@[expose] noncomputable def localSum (y : Site R R) (k : ℕ) (g : Site R R → Site R R → ℝ) : ℝ :=
  ∑ x ∈ thick {y} (k + 1), ∑ x' ∈ thick {y} (k + 1), if siteDist x x' = 1 then g x x' else 0

theorem sum_bonds_eq_localSum (hR : 3 ≤ R) {y : Site R R} {k : ℕ}
    (g : Site R R → Site R R → ℝ) (hs : ∀ x x', g x x' = g x' x)
    (h0 : ∀ x x', k ≤ siteMaxDist x y → k ≤ siteMaxDist x' y → g x x' = 0) :
    (∑ e : Bond R, g e.1 e.tip) = localSum y k fun x x' => g x x' / 2 := by
  have h1 : (∑ e : Bond R, g e.1 e.tip) =
      ∑ x, ∑ x', if siteDist x x' = 1 then g x x' / 2 else 0 := by
    rw [sum_adjacent hR fun x x' => g x x' / 2]
    exact Finset.sum_congr rfl fun e _ => by
      rw [hs e.tip e.1]
      ring
  have hfar : ∀ x x' : Site R R, x ∉ thick {y} (k + 1) → siteDist x x' = 1 →
      g x x' = 0 ∧ g x' x = 0 := by
    intro x x' hx hd
    have hx' : k + 1 < siteMaxDist x y := by
      by_contra h
      exact hx (mem_thick.mpr ⟨y, Finset.mem_singleton_self _, by omega⟩)
    have ht := siteMaxDist_triangle x x' y
    have hm := siteMaxDist_le_siteDist x x'
    have h := h0 x x' (by omega) (by omega)
    exact ⟨h, by rw [hs]; exact h⟩
  rw [h1]
  unfold localSum
  refine (Finset.sum_subset_zero_on_sdiff (Finset.subset_univ _) (fun x hx => ?_)
    fun x _ => ?_).symm
  · refine Finset.sum_eq_zero fun x' _ => ?_
    split_ifs with hd
    · change g x x' / 2 = 0
      rw [(hfar x x' (Finset.mem_sdiff.mp hx).2 hd).1, zero_div]
    · rfl
  · refine Finset.sum_subset (Finset.subset_univ _) fun x' _ hx' => ?_
    split_ifs with hd
    · change g x x' / 2 = 0
      rw [(hfar x' x hx' (by rwa [siteDist_comm'])).2, zero_div]
    · rfl

theorem torusEnergy_eq_sum (q : Config (Site R R) n) :
    torusEnergy 1 q = ∑ e : Bond R, (1 - inner ℝ (q e.1 : Amb n) (q e.tip : Amb n)) := by
  have hm : ∀ i : Fin 2, bondsMeeting (Finset.univ : Finset (Site R R)) i = Finset.univ :=
    fun i => Finset.union_eq_left.mpr (Finset.subset_univ _)
  unfold torusEnergy energyOn
  simp only [hm]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun i _ => ?_
  unfold bondEnergy
  rw [norm_sub_sq_real, norm_eq_of_mem_sphere, norm_eq_of_mem_sphere]
  change (1 : ℝ) / 2 * (1 ^ 2 - 2 * inner ℝ (q x : Amb n) (q (x + step R R i) : Amb n) + 1 ^ 2) =
    1 - inner ℝ (q x : Amb n) (q (x + step R R i) : Amb n)
  ring

theorem torusEnergy_curve (η : Site R R → ℝ) (z : Sph n) (q : Config (Site R R) n) :
    (fun t => normalizedExtension (torusEnergy 1 : Config (Site R R) n → ℝ)
      (fun x => projectedFlow (η x) t z (q x))) =
    fun t => ∑ e : Bond R, pairDeficit (η e.1) (η e.tip) z (q e.1) (q e.tip) t := by
  funext t
  rw [normalizedExtension_flow, torusEnergy_eq_sum]
  rfl

theorem flowFirst_eq (η : Site R R → ℝ) (z : Sph n) (q : Config (Site R R) n) :
    flowFirst η (torusEnergy 1) q z =
      ∑ e : Bond R, pairF (η e.1) (η e.tip) (z : Amb n) (q e.1) (q e.tip) := by
  unfold flowFirst
  rw [torusEnergy_curve]
  refine (HasDerivAt.fun_sum fun e _ => ?_).deriv
  have h := pairDeficit_deriv (η e.1) (η e.tip) z (q e.1) (q e.tip) 0
  simp only [projectedFlow_zero] at h
  exact h

theorem flowSecond_eq (η : Site R R → ℝ) (z : Sph n) (q : Config (Site R R) n) :
    flowSecond η (torusEnergy 1) q z =
      ∑ e : Bond R, pairS (η e.1) (η e.tip) (z : Amb n) (q e.1) (q e.tip) := by
  unfold flowSecond
  rw [torusEnergy_curve]
  have h1 : deriv (fun t => ∑ e : Bond R,
      pairDeficit (η e.1) (η e.tip) z (q e.1) (q e.tip) t) =
      fun t => ∑ e : Bond R, deriv (pairDeficit (η e.1) (η e.tip) z (q e.1) (q e.tip)) t := by
    funext t
    exact deriv_fun_sum fun e _ =>
      (pairDeficit_deriv (η e.1) (η e.tip) z (q e.1) (q e.tip) t).differentiableAt
  rw [h1]
  exact (HasDerivAt.fun_sum fun e _ =>
    pairDeficit_second (η e.1) (η e.tip) z (q e.1) (q e.tip)).deriv

/-- The first derivative read from the spins near the centre. -/
@[expose] noncomputable def localFirst (y : Site R R) (k : ℕ) (z : Sph n)
    (q : Config (Site R R) n) : ℝ :=
  localSum y k fun x x' =>
    pairF (logMoveCutoff y k x) (logMoveCutoff y k x') (z : Amb n) (q x) (q x') / 2

/-- The second derivative read from the spins near the centre. -/
@[expose] noncomputable def localSecond (y : Site R R) (k : ℕ) (z : Sph n)
    (q : Config (Site R R) n) : ℝ :=
  localSum y k fun x x' =>
    pairS (logMoveCutoff y k x) (logMoveCutoff y k x') (z : Amb n) (q x) (q x') / 2

theorem flowFirst_local (hR : 3 ≤ R) (y : Site R R) {k : ℕ} (hk : 2 ≤ k) (z : Sph n)
    (q : Config (Site R R) n) :
    flowFirst (logMoveCutoff y k) (torusEnergy 1) q z = localFirst y k z q := by
  rw [flowFirst_eq]
  exact sum_bonds_eq_localSum hR (fun x x' =>
    pairF (logMoveCutoff y k x) (logMoveCutoff y k x') (z : Amb n) (q x) (q x'))
    (fun x x' => pairF_swap _ _ _ _ _) fun x x' h h' => by
      rw [cutoff_eq_zero hk h, cutoff_eq_zero hk h', pairF_zero]

theorem flowSecond_local (hR : 3 ≤ R) (y : Site R R) {k : ℕ} (hk : 2 ≤ k) (z : Sph n)
    (q : Config (Site R R) n) :
    flowSecond (logMoveCutoff y k) (torusEnergy 1) q z = localSecond y k z q := by
  rw [flowSecond_eq]
  exact sum_bonds_eq_localSum hR (fun x x' =>
    pairS (logMoveCutoff y k x) (logMoveCutoff y k x') (z : Amb n) (q x) (q x'))
    (fun x x' => pairS_swap _ _ _ _ _) fun x x' h h' => by
      rw [cutoff_eq_zero hk h, cutoff_eq_zero hk h', pairS_zero]

end SigmaModel.MovesInitialSelectors
