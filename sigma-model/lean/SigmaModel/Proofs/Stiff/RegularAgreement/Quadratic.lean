module

public import SigmaModel.Proofs.Compact.LocalCentres.Pullback
public import SigmaModel.Proofs.Obs.Classes.SquareTorus
public import SigmaModel.Statements.Stiff.RegularBounds
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# RegularAgreementEstimate: the quadratic subtraction

P2:L2695–2696. Jets of the spin quadratic form of an exponentially decaying kernel at two
configurations which agree on a ball, and the decay of the Schur correction of one
observation. The constants do not depend on the volume.
-/

public section

open SigmaModel.Compact SigmaModel.Pred
open scoped Topology

namespace SigmaModel.RegularAgreement

variable {n : ℕ}

/-- The scalar product of the directions of two vectors. -/
@[expose] noncomputable def pairDot (n : ℕ) (p : Amb n × Amb n) : ℝ :=
  inner ℝ (hat p.1) (hat p.2)

private theorem isOpen_pairs : IsOpen {p : Amb n × Amb n | p.1 ≠ 0 ∧ p.2 ≠ 0} :=
  (isOpen_ne_fun continuous_fst continuous_const).inter
    (isOpen_ne_fun continuous_snd continuous_const)

private theorem contDiffAt_hat {v : Amb n} (hv : v ≠ 0) {k : WithTop ℕ∞}
    (hk : k ≤ ((⊤ : ℕ∞) : WithTop ℕ∞)) : ContDiffAt ℝ k hat v := by
  have h : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) hat v := by
    unfold hat
    exact ((contDiffAt_id.norm ℝ hv).inv (norm_ne_zero_iff.mpr hv)).smul contDiffAt_id
  exact h.of_le hk

private theorem contDiffAt_pairDot {p : Amb n × Amb n} (h1 : p.1 ≠ 0) (h2 : p.2 ≠ 0)
    {k : WithTop ℕ∞} (hk : k ≤ ((⊤ : ℕ∞) : WithTop ℕ∞)) :
    ContDiffAt ℝ k (pairDot n) p :=
  ((contDiffAt_hat h1 hk).comp p contDiffAt_fst).inner ℝ
    ((contDiffAt_hat h2 hk).comp p contDiffAt_snd)

private theorem nat_le_top (m : ℕ) : (m : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by
  exact_mod_cast (le_top : (m : ℕ∞) ≤ ⊤)

/-- The jets of the pair product are bounded on pairs of unit vectors. -/
theorem exists_pairDot_bound (n m : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ a b : Sph n,
    ‖iteratedFDeriv ℝ m (pairDot n) ((a : Amb n), (b : Amb n))‖ ≤ C := by
  have hK : IsCompact (Metric.sphere (0 : Amb n) 1 ×ˢ Metric.sphere (0 : Amb n) 1) :=
    (isCompact_sphere _ _).prod (isCompact_sphere _ _)
  have hne : ∀ v ∈ Metric.sphere (0 : Amb n) 1, v ≠ 0 := by
    intro v hv
    exact CompactLocalCentres.spin_ne_zero ⟨v, hv⟩
  have hc : ContinuousOn (iteratedFDeriv ℝ m (pairDot n))
      (Metric.sphere (0 : Amb n) 1 ×ˢ Metric.sphere (0 : Amb n) 1) := by
    intro p hp
    have h := contDiffAt_pairDot (hne _ hp.1) (hne _ hp.2) (nat_le_top (m+0))
    exact (h.continuousAt_iteratedFDeriv le_rfl).continuousWithinAt
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hc
  refine ⟨max C 0, le_max_right _ _, fun a b => ?_⟩
  exact (hC ((a : Amb n), (b : Amb n)) ⟨a.property, b.property⟩).trans (le_max_left _ _)

variable {X : Type*} [Fintype X]

private def pairRead (n : ℕ) (x y : X) : (X → Amb n) →L[ℝ] Amb n × Amb n :=
  (ContinuousLinearMap.proj x).prod (ContinuousLinearMap.proj y)

private theorem contDiffAt_pairTerm (x y : X) (q : Config X n) (m : ℕ) :
    ContDiffAt ℝ m (pairDot n ∘ pairRead n x y) (fun z => (q z : Amb n)) :=
  (contDiffAt_pairDot (p := pairRead n x y fun z => (q z : Amb n))
    (CompactLocalCentres.spin_ne_zero (q x)) (CompactLocalCentres.spin_ne_zero (q y))
    (nat_le_top m)).comp _ (pairRead n x y).contDiff.contDiffAt

private theorem iteratedFDeriv_pairTerm (x y : X) (q : Config X n) (m : ℕ)
    (u : Fin m → X → Amb n) :
    iteratedFDeriv ℝ m (pairDot n ∘ pairRead n x y) (fun z => (q z : Amb n)) u =
      iteratedFDeriv ℝ m (pairDot n) ((q x : Amb n), (q y : Amb n))
        (fun k => (u k x, u k y)) := by
  set s : Set (Amb n × Amb n) := {p | p.1 ≠ 0 ∧ p.2 ≠ 0} with hs
  have hso : IsOpen s := isOpen_pairs
  have hmem : pairRead n x y (fun z => (q z : Amb n)) ∈ s :=
    ⟨CompactLocalCentres.spin_ne_zero (q x), CompactLocalCentres.spin_ne_zero (q y)⟩
  have hf : ContDiffOn ℝ m (pairDot n) s := fun p hp =>
    (contDiffAt_pairDot hp.1 hp.2 (nat_le_top m)).contDiffWithinAt
  have hpre : IsOpen (pairRead n x y ⁻¹' s) := hso.preimage (pairRead n x y).continuous
  have h := (pairRead n x y).iteratedFDerivWithin_comp_right hf hso.uniqueDiffOn
    hpre.uniqueDiffOn (x := fun z => (q z : Amb n)) hmem (i := m) le_rfl
  rw [iteratedFDerivWithin_of_isOpen m hpre hmem,
    iteratedFDerivWithin_of_isOpen m hso hmem] at h
  rw [h]
  rfl

private theorem normalizedExtension_quadratic (K : Matrix X X ℝ) (q : Config X n) :
    normalizedExtension (spinQuadratic (n := n) K) =ᶠ[𝓝 (fun z => (q z : Amb n))]
      fun w => ∑ x, ∑ y, (K x y / 2) • (pairDot n ∘ pairRead n x y) w := by
  have ho : IsOpen {w : X → Amb n | ∀ x, w x ≠ 0} := by
    have he : {w : X → Amb n | ∀ x, w x ≠ 0} = ⋂ x, {w : X → Amb n | w x ≠ 0} := by
      ext w
      simp
    rw [he]
    exact isOpen_iInter_of_finite fun x => isOpen_ne_fun (continuous_apply x) continuous_const
  filter_upwards [ho.mem_nhds fun x => CompactLocalCentres.spin_ne_zero (q x)] with w hw
  unfold normalizedExtension
  rw [dite_eq_left hw]
  unfold spinQuadratic
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun y _ => ?_
  change K x y * inner ℝ (hat (w x)) (hat (w y)) / 2 =
    (K x y / 2) * inner ℝ (hat (w x)) (hat (w y))
  ring

/-- The normalized extension of a spin quadratic form is smooth at every unit field. -/
theorem contDiffAt_quadratic (K : Matrix X X ℝ) (q : Config X n) (m : ℕ) :
    ContDiffAt ℝ m (normalizedExtension (spinQuadratic (n := n) K))
      (fun z => (q z : Amb n)) := by
  refine ContDiffAt.congr_of_eventuallyEq ?_ (normalizedExtension_quadratic K q)
  refine ContDiffAt.sum fun x _ => ContDiffAt.sum fun y _ => ?_
  exact (contDiffAt_pairTerm x y q m).const_smul (K x y / 2)

private theorem jet_quadratic [DecidableEq X] (K : Matrix X X ℝ) (q : Config X n) {m : ℕ}
    (I : Fin m → X) (v : Fin m → Amb n) :
    jet (spinQuadratic (n := n) K) q I v =
      ∑ x, ∑ y, (K x y / 2) *
        iteratedFDeriv ℝ m (pairDot n) ((q x : Amb n), (q y : Amb n))
          (fun k => ((Pi.single (I k) (v k) : X → Amb n) x,
            (Pi.single (I k) (v k) : X → Amb n) y)) := by
  unfold jet
  rw [((normalizedExtension_quadratic K q).iteratedFDeriv ℝ m).eq_of_nhds]
  have hterm : ∀ x y : X, ContDiffAt ℝ m
      (fun w => (K x y / 2) • (pairDot n ∘ pairRead n x y) w) (fun z => (q z : Amb n)) :=
    fun x y => (contDiffAt_pairTerm x y q m).const_smul (K x y / 2)
  rw [iteratedFDeriv_fun_sum_apply fun x _ => ContDiffAt.sum fun y _ => hterm x y, sum_apply]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [iteratedFDeriv_fun_sum_apply fun y _ => hterm x y, sum_apply]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [iteratedFDeriv_const_smul_apply' (contDiffAt_pairTerm x y q m)]
  change (K x y / 2) * iteratedFDeriv ℝ m (pairDot n ∘ pairRead n x y) _ _ = _
  rw [iteratedFDeriv_pairTerm]

/-- Jets of a decaying spin quadratic form at two configurations which agree on a ball around
one label. Half of the decay of the kernel is used for the lattice sum. -/
theorem quadratic_jet_agreement (n m : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (R : ℕ) [NeZero R] (K : Matrix (Site R R) (Site R R) ℝ) (B rate S : ℝ),
      0 ≤ B → 0 ≤ rate → (∀ x y, |K x y| ≤ B * Real.exp (-rate * siteDist x y)) →
      ∀ (q q' : Config (Site R R) n) (I : Fin m → Site R R) (v : Fin m → Amb n),
        (∀ k, ‖v k‖ ≤ 1) → ∀ (i : Fin m) (l : ℕ),
        (∀ y, siteDist y (I i) ≤ l → q y = q' y) →
        (∑ y : Site R R, Real.exp (-(rate/2) * siteDist (I i) y)) ≤ S →
        |jet (spinQuadratic (n := n) K) q I v - jet (spinQuadratic (n := n) K) q' I v| ≤
          2*C*B*S * Real.exp (-(rate/2) * l) := by
  obtain ⟨C, hC, hbound⟩ := exists_pairDot_bound n m
  refine ⟨C, hC, ?_⟩
  intro R _ K B rate S hB hrate hK q q' I v hv i l hagree hS
  set o := I i with ho
  set u : Fin m → Site R R → Amb n := fun k => Pi.single (I k) (v k) with hu
  set T : Config (Site R R) n → Site R R → Site R R → ℝ := fun p x y =>
    iteratedFDeriv ℝ m (pairDot n) ((p x : Amb n), (p y : Amb n)) (fun k => (u k x, u k y))
    with hT
  set f : Site R R → ℝ := fun z =>
    if l < siteDist o z then Real.exp (-rate * siteDist o z) else 0 with hf
  have hf0 : ∀ z, 0 ≤ f z := by
    intro z
    simp only [hf]
    split_ifs <;> positivity
  have hu1 : ∀ k x, ‖u k x‖ ≤ 1 := by
    intro k x
    simp only [hu, Pi.single_apply]
    split_ifs
    · exact hv k
    · simp
  have hTb : ∀ p x y, |T p x y| ≤ C := by
    intro p x y
    have h := (iteratedFDeriv ℝ m (pairDot n) ((p x : Amb n), (p y : Amb n))).le_opNorm
      (fun k => (u k x, u k y))
    have hp : (∏ k, ‖(u k x, u k y)‖) ≤ 1 :=
      Finset.prod_le_one₀ (fun k _ => norm_nonneg _) fun k _ => by
        rw [Prod.norm_def]
        exact max_le (hu1 k x) (hu1 k y)
    calc |T p x y| ≤ _ := h
      _ ≤ C * 1 := mul_le_mul (hbound (p x) (p y)) hp
          (Finset.prod_nonneg fun _ _ => norm_nonneg _) hC
      _ = C := mul_one C
  have hpair : ∀ x y, |(K x y / 2) * T q x y - (K x y / 2) * T q' x y| ≤
      C * B * ((if x = o then f y else 0) + (if y = o then f x else 0)) := by
    intro x y
    have hrhs : 0 ≤ C * B * ((if x = o then f y else 0) + (if y = o then f x else 0)) := by
      have h1 : 0 ≤ (if x = o then f y else 0) := by split_ifs <;> simp [hf0]
      have h2 : 0 ≤ (if y = o then f x else 0) := by split_ifs <;> simp [hf0]
      exact mul_nonneg (mul_nonneg hC hB) (add_nonneg h1 h2)
    have hqo : q o = q' o := hagree o (by simp [siteDist])
    have hmain : T q x y = T q' x y ∨
        |K x y| ≤ B * ((if x = o then f y else 0) + (if y = o then f x else 0)) := by
      by_cases hx : x = o
      · by_cases hy : siteDist y o ≤ l
        · left
          simp only [hT, hx, hqo, hagree y hy]
        · right
          have hfar : l < siteDist o y := by
            rw [SquareTorus.siteDist_comm]
            omega
          have h1 : (if x = o then f y else 0) = Real.exp (-rate * siteDist o y) := by
            simp [hx, hf, hfar]
          refine (hK x y).trans (mul_le_mul_of_nonneg_left ?_ hB)
          rw [h1, hx]
          exact le_add_of_nonneg_right (by split_ifs <;> simp [hf0])
      · by_cases hy : y = o
        · by_cases hxl : siteDist x o ≤ l
          · left
            simp only [hT, hy, hqo, hagree x hxl]
          · right
            have hfar : l < siteDist o x := by
              rw [SquareTorus.siteDist_comm]
              omega
            have h2 : (if y = o then f x else 0) = Real.exp (-rate * siteDist o x) := by
              simp [hy, hf, hfar]
            refine (hK x y).trans (mul_le_mul_of_nonneg_left ?_ hB)
            rw [h2, hy, SquareTorus.siteDist_comm x o]
            exact le_add_of_nonneg_left (by split_ifs; simp)
        · left
          have hz : ∀ p : Config (Site R R) n, T p x y = 0 := by
            intro p
            refine ContinuousMultilinearMap.map_coord_zero _ i ?_
            have hux : u i x = 0 := by
              simp only [hu]
              exact Pi.single_eq_of_ne hx _
            have huy : u i y = 0 := by
              simp only [hu]
              exact Pi.single_eq_of_ne hy _
            rw [hux, huy]
            rfl
          rw [hz q, hz q']
    rcases hmain with h | h
    · rw [h, sub_self, abs_zero]
      exact hrhs
    · rw [← mul_sub, abs_mul, abs_div, abs_two]
      have hd : |T q x y - T q' x y| ≤ 2*C :=
        (abs_sub _ _).trans (by linarith [hTb q x y, hTb q' x y])
      calc |K x y| / 2 * |T q x y - T q' x y|
          ≤ |K x y| / 2 * (2*C) := mul_le_mul_of_nonneg_left hd (by positivity)
        _ = C * |K x y| := by ring
        _ ≤ C * (B * ((if x = o then f y else 0) + (if y = o then f x else 0))) :=
            mul_le_mul_of_nonneg_left h hC
        _ = _ := by ring
  have hfsum : (∑ z, f z) ≤ S * Real.exp (-(rate/2) * l) := by
    calc (∑ z, f z)
        ≤ ∑ z, Real.exp (-(rate/2) * siteDist o z) * Real.exp (-(rate/2) * l) := by
          refine Finset.sum_le_sum fun z _ => ?_
          simp only [hf]
          split_ifs with h
          · rw [← Real.exp_add]
            refine Real.exp_le_exp.mpr ?_
            have hl : (l : ℝ) ≤ siteDist o z := by exact_mod_cast h.le
            nlinarith
          · positivity
      _ = (∑ z, Real.exp (-(rate/2) * siteDist o z)) * Real.exp (-(rate/2) * l) :=
          (Finset.sum_mul ..).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right hS (Real.exp_nonneg _)
  rw [jet_quadratic, jet_quadratic, ← Finset.sum_sub_distrib]
  change |∑ x, ((∑ y, (K x y / 2) * T q x y) - ∑ y, (K x y / 2) * T q' x y)| ≤ _
  simp only [← Finset.sum_sub_distrib]
  calc _ ≤ ∑ x, ∑ y, |(K x y / 2) * T q x y - (K x y / 2) * T q' x y| :=
        (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun x _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ x, ∑ y, C * B * ((if x = o then f y else 0) + (if y = o then f x else 0)) :=
        Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => hpair x y
    _ = C * B * (2 * ∑ z, f z) := by
        have h1 : (∑ x, ∑ y, (if x = o then f y else 0)) = ∑ z, f z := by
          rw [Finset.sum_comm]
          simp
        have h2 : (∑ x, ∑ y, (if y = o then f x else 0)) = ∑ z, f z := by
          simp
        simp only [← Finset.mul_sum, Finset.sum_add_distrib]
        rw [h1, h2, two_mul]
    _ ≤ C * B * (2 * (S * Real.exp (-(rate/2) * l))) := by
        exact mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hC hB)
    _ = _ := by ring

/-- The Schur correction of one observation decays like the prediction kernel. -/
theorem abs_gridSchur_le (g : Grid) (φ : ℝ → ℝ) (hφ : ∀ x, 0 ≤ φ x)
    (K : Matrix g.X g.X ℝ) {a B rate : ℝ} (hB : 0 ≤ B) (hra : rate ≤ a)
    (hP : ∀ x Y, |g.P φ K x Y| ≤ B * Real.exp (-a * siteDist (g.index x) Y)) (Y Z : g.Y) :
    |GridSchur g φ K Y Z| ≤ (1+B) * Real.exp (-rate * siteDist Y Z) := by
  have hraw : ∀ x, 0 ≤ g.raw φ Y x := by
    intro x
    unfold Grid.raw
    split_ifs
    · exact mul_nonneg (hφ _) (hφ _)
    · exact le_rfl
  have hQ0 : ∀ x, 0 ≤ g.Q φ Y x := fun x =>
    div_nonneg (hraw x) (Finset.sum_nonneg fun z _ => hraw z)
  have hQ1 : (∑ x, g.Q φ Y x) ≤ 1 := by
    unfold Grid.Q
    rw [← Finset.sum_div]
    exact div_self_le_one _
  have hQP : |(g.Q φ * g.P φ K) Y Z| ≤ B * Real.exp (-rate * siteDist Y Z) := by
    rw [Matrix.mul_apply]
    have hterm : ∀ x, |g.Q φ Y x * g.P φ K x Z| ≤
        g.Q φ Y x * (B * Real.exp (-rate * siteDist Y Z)) := by
      intro x
      rw [abs_mul, abs_of_nonneg (hQ0 x)]
      by_cases hx : g.index x = Y
      · refine mul_le_mul_of_nonneg_left ((hP x Z).trans ?_) (hQ0 x)
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hB
        rw [hx]
        exact mul_le_mul_of_nonneg_right (neg_le_neg hra) (Nat.cast_nonneg _)
      · have hz : g.Q φ Y x = 0 := by
          unfold Grid.Q Grid.raw
          simp [hx]
        simp [hz]
    calc |∑ x, g.Q φ Y x * g.P φ K x Z|
        ≤ ∑ x, g.Q φ Y x * (B * Real.exp (-rate * siteDist Y Z)) :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => hterm x)
      _ = (∑ x, g.Q φ Y x) * (B * Real.exp (-rate * siteDist Y Z)) :=
          (Finset.sum_mul ..).symm
      _ ≤ 1 * (B * Real.exp (-rate * siteDist Y Z)) :=
          mul_le_mul_of_nonneg_right hQ1 (mul_nonneg hB (Real.exp_nonneg _))
      _ = _ := one_mul _
  have hone : |(1 : Matrix g.Y g.Y ℝ) Y Z| ≤ Real.exp (-rate * siteDist Y Z) := by
    by_cases h : Y = Z
    · subst h
      simp [siteDist]
    · simp [h, Real.exp_nonneg]
  unfold GridSchur
  rw [Matrix.sub_apply, add_mul, one_mul]
  exact (abs_sub _ _).trans (add_le_add hone hQP)

end SigmaModel.RegularAgreement
