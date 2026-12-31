module

public import SigmaModel.Proofs.Hist.RateRows.Geometry
public import SigmaModel.Proofs.Moves.Mixture
public import SigmaModel.Proofs.Hist.InverseEnergy.Measure
public import SigmaModel.Proofs.Hist.InverseEnergy.Interaction

/-!
# Deletion weights for the derivative of the history mean

P2:L3833–3836. The farthest distance from the derivative site and the least
distance from the cut centre supply a factor decaying in the distance between
the two centres. The remaining weight can be summed over sites via the history moments.
-/

public section

open MeasureTheory
open SigmaModel.Compact SigmaModel.Hist

namespace SigmaModel.DelReverseResidualBias

/-- Allocate one part of the deletion decay to the distance between the derivative
site and the cut centre, and one part to the nearest site of the word. -/
theorem score_weight_le {R : ℕ} (o y : Site R R) (S : Finset (Site R R))
    (hS : S.Nonempty) {ρ u : ℝ} (hρ : 0 ≤ ρ) (hu : ρ ≤ u) :
    Real.exp (-u * S.sup (siteDist y)) * Real.exp (-2 * ρ * setDistance {o} S) ≤
      Real.exp (-ρ * siteDist o y) * ∑ x ∈ S, Real.exp (-ρ * siteDist o x) := by
  obtain ⟨o', ho', x, hx, he⟩ :=
    HistoryRateRows.exists_siteDist_eq_setDistance (Finset.singleton_nonempty o) hS
  rw [Finset.mem_singleton] at ho'
  subst o'
  have ht : siteDist o y ≤ siteDist o x + S.sup (siteDist y) := by
    refine (CompactLocalCentres.siteDist_triangle o x y).trans ?_
    rw [SquareTorus.siteDist_comm x y]
    exact Nat.add_le_add_left (Finset.le_sup (f := siteDist y) hx) _
  calc
    _ ≤ Real.exp (-ρ * siteDist o y) * Real.exp (-ρ * siteDist o x) := by
      rw [he, ← Real.exp_add, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have htr : (siteDist o y : ℝ) ≤ (siteDist o x : ℝ) + ↑(S.sup (siteDist y)) := by
        exact_mod_cast ht
      have hrate := mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg (S.sup (siteDist y)))
      linarith [mul_le_mul_of_nonneg_left htr hρ]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (f := fun z => Real.exp (-ρ * siteDist o z))
        (fun _ _ => Real.exp_nonneg _) hx) (Real.exp_nonneg _)

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    [Fintype J] [LinearOrder J] {R n : ℕ} [NeZero R]

private noncomputable def siteMomentTerm (p : StepData X Y (Site R R) J n)
    (x : Site R R) (γ : p.Collection) : ℝ :=
  ∑ j, Sum.elim (fun _ => 0) (fun w =>
    if x ∈ w.sites then Real.exp (w.1.count + setDiameter w.sites : ℝ) else 0) (γ j)

omit [DecidableEq X] [DecidableEq Y] [NeZero R] in
private theorem moment_one_eq (p : StepData X Y (Site R R) J n)
    (r : State X Y n) (x : Site R R) :
    p.moment ∅ r x 1 = ∫ γ, siteMomentTerm p x γ ∂p.π ∅ r := by
  unfold StepData.moment siteMomentTerm
  refine integral_congr_ae (.of_forall fun γ => ?_)
  simp only [Real.rpow_one, one_mul, members, Finset.sum_filter]
  exact Finset.sum_congr rfl fun j _ => by cases γ j <;> simp

omit [DecidableEq X] [DecidableEq Y] in
private theorem moment_integrable (p : StepData X Y (Site R R) J n) (r : State X Y n)
    [IsFiniteMeasure (p.π ∅ r)] (x : Site R R) : Integrable (siteMomentTerm p x) (p.π ∅ r) := by
  let w (g : p.Word) : ℝ :=
    if x ∈ g.sites then Real.exp (g.1.count + setDiameter g.sites : ℝ) else 0
  have hw : Measurable w := by
    apply Compact.measurable_sigma_iff
    intro s
    let S := s.1.biUnion fun j => (p.rules j).patch
    change Measurable (fun _ => if x ∈ S then Real.exp (s.count + setDiameter S : ℝ) else 0)
    exact measurable_const
  unfold siteMomentTerm
  refine integrable_finsetSum _ fun j _ => ?_
  have hm : Measurable (fun γ : p.Collection => Sum.elim (fun _ => 0) w (γ j)) :=
    (measurable_const.sumElim hw).comp (measurable_pi_apply j)
  refine Integrable.of_bound hm.aestronglyMeasurable
    (Real.exp (p.budget + setDiameter (Finset.univ : Finset (Site R R)))) (.of_forall fun γ => ?_)
  rcases γ j with z | g
  · simpa only [Sum.elim_inl, norm_zero] using (Real.exp_nonneg
      (p.budget + setDiameter (Finset.univ : Finset (Site R R)) : ℝ))
  · change ‖w g‖ ≤ _
    unfold w
    split_ifs with hx
    · rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
      apply Real.exp_le_exp.mpr
      have h₁ : g.1.count ≤ p.budget := by
        refine (Finset.card_le_univ _).trans ?_
        rw [Fintype.card_fin]
        exact Nat.le_of_lt_succ g.1.2.1.isLt
      have h₂ : setDiameter g.sites ≤ setDiameter (Finset.univ : Finset (Site R R)) :=
        (Finset.sup_mono_fun fun x _ => Finset.sup_mono (Finset.subset_univ _)).trans
          (Finset.sup_mono (Finset.subset_univ _))
      exact add_le_add (Nat.cast_le.mpr h₁) (Nat.cast_le.mpr h₂)
    · simpa only [norm_zero] using Real.exp_nonneg _

omit [DecidableEq X] [DecidableEq Y] in
/-- A squared deletion estimate obtained by grouping the words by their nearest site. -/
theorem localized_deletion_form (p : StepData X Y (Site R R) J n) (r : State X Y n)
    [IsFiniteMeasure (p.π ∅ r)] {u ρ K B N M : ℝ} (hρ : 0 ≤ ρ) (hu : ρ ≤ u)
    (hB : 0 ≤ B) (o y : Site R R) {f : p.Collection → ℂ}
    (hf : Measurable f) (hM : ∀ γ, ‖f γ‖ ≤ M)
    (hmom : ∀ x, p.moment ∅ r x 1 ≤ B)
    (hsum : ∑ x, Real.exp (-ρ * siteDist o x) ≤ N)
    (hdel : ∀ᵐ γ ∂p.π ∅ r, ∀ j w, γ j = .inr w →
      w.sites.Nonempty ∧ ‖f γ - f (Collection.erase γ j)‖ ≤
        K * Real.exp (-ρ * setDistance {o} w.sites)) :
    p.form ∅ r (spatialWeight p y u) f ≤
      K ^ 2 * Real.exp (-ρ * siteDist o y) * (B * N) := by
  let b (x : Site R R) := Real.exp (-ρ * siteDist o x)
  let L := K ^ 2 * Real.exp (-ρ * siteDist o y)
  let G (γ : p.Collection) := ∑ j, Sum.elim (fun _ => 0) (spatialWeight p y u) (γ j) *
    ‖f γ - f (Collection.erase γ j)‖ ^ 2
  have hG : Integrable G (p.π ∅ r) := by
    refine integrable_finsetSum _ fun j _ => ?_
    have ht : Measurable fun γ : p.Collection =>
        Sum.elim (fun _ => 0) (spatialWeight p y u) (γ j) :=
      (measurable_const.sumElim
        (HistoryInverseEnergy.bounded_spatialWeight (d := p) y u).measurable).comp
        (measurable_pi_apply j)
    have hd := (hf.sub
      (hf.comp (HistoryInverseEnergy.measurable_erase (d := p) j))).norm.pow_const 2
    refine Integrable.of_bound (ht.mul hd).aestronglyMeasurable ((M + M) ^ 2)
      (.of_forall fun γ => ?_)
    rcases γ j with z | w
    · simpa using sq_nonneg (M + M)
    · change ‖spatialWeight p y u w * ‖f γ - f (Collection.erase γ j)‖ ^ 2‖ ≤ _
      have h₁ : spatialWeight p y u w ≤ 1 := Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hρ.trans hu)) (Nat.cast_nonneg _))
      have h₀ : 0 ≤ spatialWeight p y u w := Real.exp_nonneg _
      rw [Real.norm_of_nonneg (mul_nonneg h₀ (sq_nonneg _))]
      exact (mul_le_mul h₁ (pow_le_pow_left₀ (norm_nonneg _)
        ((norm_sub_le _ _).trans (add_le_add (hM _) (hM _))) 2) (sq_nonneg _) zero_le_one)
        |>.trans_eq (one_mul _)
  have hform : p.form ∅ r (spatialWeight p y u) f = ∫ γ, G γ ∂p.π ∅ r := by
    unfold StepData.form G members
    refine integral_congr_ae (.of_forall fun γ => ?_)
    dsimp only
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun j _ => by cases γ j <;> simp
  have hInt (x : Site R R) :
      Integrable (fun γ => b x * siteMomentTerm p x γ) (p.π ∅ r) :=
    (moment_integrable p r x).const_mul _
  rw [hform]
  calc
    _ ≤ ∫ γ, L * ∑ x, b x * siteMomentTerm p x γ ∂p.π ∅ r := by
      apply integral_mono_ae hG ((integrable_finsetSum _ fun x _ => hInt x).const_mul _)
      filter_upwards [hdel] with γ hγ
      unfold G siteMomentTerm
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
      refine Finset.sum_le_sum fun j _ => ?_
      rcases hj : γ j with z | w
      · simp
      · simp only [Sum.elim_inr]
        obtain ⟨hw, hd⟩ := hγ j w hj
        have hsq := pow_le_pow_left₀ (norm_nonneg _) hd 2
        change Real.exp (-u * w.sites.sup (siteDist y)) *
          ‖f γ - f (Collection.erase γ j)‖ ^ 2 ≤ _
        calc
          _ ≤ Real.exp (-u * w.sites.sup (siteDist y)) *
              (K * Real.exp (-ρ * setDistance {o} w.sites)) ^ 2 :=
            mul_le_mul_of_nonneg_left hsq (Real.exp_nonneg _)
          _ = K ^ 2 * (Real.exp (-u * w.sites.sup (siteDist y)) *
              Real.exp (-2 * ρ * setDistance {o} w.sites)) := by
            rw [mul_pow, ← Real.exp_nat_mul]
            push_cast
            rw [show (2 : ℝ) * (-ρ * setDistance {o} w.sites) =
              -2 * ρ * setDistance {o} w.sites by ring]
            ring
          _ ≤ L * (∑ x ∈ w.sites, b x) := by
            simpa only [L, b, mul_assoc] using
              mul_le_mul_of_nonneg_left (score_weight_le o y w.sites hw hρ hu) (sq_nonneg K)
          _ ≤ _ := by
            rw [Finset.mul_sum]
            refine (Finset.sum_le_sum fun x hx => ?_).trans
              (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun x _ _ => ?_)
            · rw [ite_eq_left hx, ← mul_assoc]
              exact le_mul_of_one_le_right (by dsimp [L, b]; positivity)
                (Real.one_le_exp_iff.mpr (by positivity))
            · by_cases hx : x ∈ w.sites <;> simp only [hx, ite_true, ite_false] <;>
                dsimp [L, b] <;> positivity
    _ = L * ∑ x, b x * (p.moment ∅ r x 1) := by
      rw [integral_const_mul, integral_finsetSum _ (fun x _ => hInt x)]
      simp only [moment_one_eq, integral_const_mul]
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_left ?_ (by dsimp [L]; positivity)
      calc
        _ ≤ ∑ x, b x * B :=
          Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hmom x) (Real.exp_nonneg _)
        _ ≤ B * N := by
          rw [← Finset.sum_mul, mul_comm B]
          exact mul_le_mul_of_nonneg_right hsum hB

end SigmaModel.DelReverseResidualBias
