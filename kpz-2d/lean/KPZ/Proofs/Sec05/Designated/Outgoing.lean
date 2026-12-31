module

public import KPZ.Statements.Sec05.Energy
public import KPZ.Proofs.Sec05.Designated.Cross
public import KPZ.Proofs.Sec05.Designated.Incoming
import KPZ.Proofs.Sec05.Designated.Marks
import KPZ.Proofs.Sec05.Free.Heat
import KPZ.Proofs.Sec08.Resolvent.HeatPeriodization
import KPZ.Proofs.Sec08.Resolvent.Mollifier
import KPZ.Proofs.Sec09a.LocalTest.EndpointDensities
import KPZ.Proofs.Common.FiniteProducts
import KPZ.Proofs.Common.Lattice

/-!
# Outgoing test integral for designated pairs

The estimate in Step 3 of the proof of Proposition 5.10 is first conditional on the
lifted means. The average over the lifts then gives the product of
the incoming pair marks.
-/

open MeasureTheory Set
open scoped ENNReal

namespace KPZ.Designated

/-- The nonnegative weighted output test. -/
@[expose] public noncomputable def testWeight (η : Mollifier) (l : ℝ≥0∞) (d v T D : ℝ)
    {q : ℕ} (X : Fin (q * 2) → Plane) : ℝ≥0∞ :=
  endpointWeight η l d v (Real.sqrt T) X * ENNReal.ofReal (designatedPairs η l D q X)

public theorem designatedPairs_nonneg (η : Mollifier) (l : ℝ≥0∞) (D : ℝ) (q : ℕ)
    (X : Fin (q * 2) → Plane) : 0 ≤ designatedPairs η l D q X :=
  Finset.prod_nonneg fun _ _ => tsum_nonneg fun _ => resolvent_rescale_autocorr_nonneg η _

public theorem measurable_designatedPairs (η : Mollifier) {l : ℝ≥0∞} (hl : 0 < l)
    {D : ℝ} (hD : 0 < D) (q : ℕ) : Measurable (designatedPairs η l D q) :=
  Finset.measurable_prod _ fun a _ => (resolvent_continuous_periodize_autocorr η hD hl).measurable.comp
    ((measurable_pi_apply (finProdFinEquiv (a, 0))).sub (measurable_pi_apply (finProdFinEquiv (a, 1))))

public theorem measurable_testWeight (η : Mollifier) {l : ℝ≥0∞} (hl : 0 < l)
    {d v T D : ℝ} (hD : 0 < D) (q : ℕ) :
    Measurable (testWeight (q := q) η l d v T D) :=
  (measurable_endpointWeight η l d v _ _).mul (measurable_designatedPairs η hl hD q).ennreal_ofReal

private theorem density_on_pairs {q : ℕ} (g : Fin (q * 2) → ℝ≥0∞) :
    (∏ i, g i) = ∏ a : Fin q, g (finProdFinEquiv (a, 0)) * g (finProdFinEquiv (a, 1)) := by
  rw [← Fintype.prod_equiv finProdFinEquiv (fun ab => g (finProdFinEquiv ab)) g (fun _ => rfl),
    Fintype.prod_prod_type]
  simp only [Fin.prod_univ_two]

private theorem pair_bridge_bound (η : Mollifier) {l : ℝ≥0∞} {d v D T : ℝ}
    (hD : 0 < D) (hDT : D ≤ Real.sqrt T) (hT₁ : T ≤ 1) (m p : Plane × Plane) :
    rho η l D (p.1 - p.2) * weight η l d v (Real.sqrt T) (p.1 - p.2) *
      (moments_cellHeat l (T / (1 + T)) (p.1 - m.1) *
        moments_cellHeat l (T / (1 + T)) (p.2 - m.2)) ≤
      ENNReal.ofReal (16 * Real.exp (1 / 128)) * centreWeight l T m.1 m.2 *
        pairLawDensity η l d v T D m p := by
  by_cases hp : torusNorm l (p.1 - p.2) ≤ D / 4
  · have hT := Real.sqrt_pos.mp (hD.trans_le hDT)
    have he := cellHeat_pair_le hT hT₁ m.1 m.2 p.1 p.2 (hp.trans (by linarith))
    exact (mul_le_mul_right he _).trans_eq (by unfold pairLawDensity; ac_rfl)
  · rw [rho_zero_of_far η l hD (lt_of_not_ge hp), zero_mul, zero_mul]
    exact zero_le

private theorem exists_output_centres (η : Mollifier) (q : ℕ) (hq : 2 ≤ q) :
    ∃ B : ℝ≥0∞, B < ⊤ ∧ ∀ {l : ℝ≥0∞} {d v T D : ℝ},
      1 ≤ l → l < ⊤ → WeakCoupling η (2 * Real.pi) d v → d ≤ D → D ≤ Real.sqrt T → T ≤ 1 →
      ∀ m : Fin (q * 2) → Plane,
        (∫⁻ X in cellPi l (q * 2), testWeight η l d v T D X *
          ∏ i, moments_cellHeat l (T / (1 + T)) (X i - m i)) ≤
          B * pairScale η d v T D ^ q *
            ∏ a : Fin q, centreWeight l T (m (finProdFinEquiv (a, 0))) (m (finProdFinEquiv (a, 1))) := by
  obtain ⟨B, hB, hcross⟩ := exists_cross_bound η q hq
  obtain ⟨K, _, hK, _, hrows⟩ := exists_pair_row_bounds η
  let c := ENNReal.ofReal (16 * Real.exp (1 / 128))
  refine ⟨c ^ q * B, ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top) hB, ?_⟩
  intro l d v T D hl hlt hw hdD hDT hT₁ m
  let μ := cellMeasure l
  let ν := Measure.pi (fun _ : Fin q => μ.prod μ)
  let r := Real.sqrt T
  let p (a : Fin q) := (m (finProdFinEquiv (a, 0)), m (finProdFinEquiv (a, 1)))
  let C := ∏ a, centreWeight l T (p a).1 (p a).2
  let F (X : Fin (q * 2) → Plane) := testWeight η l d v T D X *
    ∏ i, moments_cellHeat l (T / (1 + T)) (X i - m i)
  let G (W : Fin q → Plane × Plane) := ∏ ij ∈ crossEdges q, edgeWeight η l d v r ij (assemble W)
  let Dens (W : Fin q → Plane × Plane) := ∏ a, pairLawDensity η l d v T D (p a) (W a)
  have hD := hw.d_pos.trans_le hdD
  have hT := Real.sqrt_pos.mp (hD.trans_le hDT)
  have hl₀ := zero_lt_one.trans_le hl
  have hm₀ (i : Fin (q * 2)) : Measurable (fun X : Fin (q * 2) → Plane => X i - m i) := by
    exact (measurable_pi_apply i : Measurable (fun X : Fin (q * 2) → Plane => X i)).sub_const (m i)
  have hF : Measurable F := (measurable_testWeight η hl₀ hD q).mul
    (Finset.measurable_prod _ fun i _ => (measurable_cellHeat l _).comp (hm₀ i))
  have hG : Measurable G := Finset.measurable_prod _ fun ij _ =>
    (measurable_edgeWeight η l d v r ij).comp measurable_assemble
  have hDens : Measurable Dens := Finset.measurable_prod _ fun a _ =>
    (measurable_pairLawDensity η hl₀ hD (p a)).comp (measurable_pi_apply a)
  have hμ : volume.restrict (cellPi l (q * 2)) = Measure.pi (fun _ : Fin (q * 2) => μ) := by
    rw [volume_pi, cellPi, Measure.restrict_pi_pi]
    rfl
  have hm (W : Fin q → Plane × Plane) : F (assemble W) ≤ (c ^ q * C) * (Dens W * G W) := by
    let a (i : Fin q) := rho η l D ((W i).1 - (W i).2)
    let b (i : Fin q) := weight η l d v r ((W i).1 - (W i).2)
    let g (i : Fin q) := moments_cellHeat l (T / (1 + T)) ((W i).1 - (p i).1) *
      moments_cellHeat l (T / (1 + T)) ((W i).2 - (p i).2)
    have ht : ENNReal.ofReal (designatedPairs η l D q (assemble W)) = ∏ i, a i := by
      let f (i : Fin q) := periodize l (rescale D η.autocorr) ((W i).1 - (W i).2)
      have hf (i : Fin q) (_ : i ∈ Finset.univ) : 0 ≤ f i :=
        tsum_nonneg fun _ => resolvent_rescale_autocorr_nonneg η _
      simp only [designatedPairs, assemble_zero, assemble_one]
      change ENNReal.ofReal (∏ i, f i) = _
      exact ENNReal.ofReal_prod_of_nonneg hf
    calc
      _ = (∏ i, a i * b i * g i) * G W := by
        unfold F testWeight
        rw [endpointWeight_split, ht, density_on_pairs]
        simp only [assemble_zero, assemble_one]
        change (((∏ i, b i) * G W) * ∏ i, a i) * ∏ i, g i = _
        simp only [Finset.prod_mul_distrib]
        ac_rfl
      _ ≤ (∏ i, c * centreWeight l T (p i).1 (p i).2 * pairLawDensity η l d v T D (p i) (W i)) *
          G W := by
        refine mul_le_mul_left (Finset.prod_le_prod fun i _ => ?_) _
        exact pair_bridge_bound η hD hDT hT₁ (p i) (W i)
      _ = _ := by
        simp only [Finset.prod_mul_distrib, Dens, C, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          mul_assoc]
  let : ∀ a, IsFiniteMeasure (pairLaw η l d v T D (p a)) := fun a =>
    ⟨((pairLaw_marginals hl₀ hT hD (p a)
      (fun x => (hrows hl hlt hw hdD hDT hT₁ (p a) x).1)
      (fun x => (hrows hl hlt hw hdD hDT hT₁ (p a) x).2.1)).1).trans_lt
        (ENNReal.mul_lt_top hK ENNReal.ofReal_lt_top)⟩
  calc
    _ = ∫⁻ W, F (assemble W) ∂ν := by
      rw [hμ]
      exact ((measurePreserving_assemble (fun _ : Fin (q * 2) => μ)).lintegral_comp hF).symm
    _ ≤ ∫⁻ W, (c ^ q * C) * (Dens W * G W) ∂ν := lintegral_mono hm
    _ ≤ _ := by
      let : ∀ a, SigmaFinite ((μ.prod μ).withDensity (pairLawDensity η l d v T D (p a))) :=
        fun a => show SigmaFinite (pairLaw η l d v T D (p a)) from inferInstance
      have hh := lintegral_withDensity_eq_lintegral_mul ν hDens hG
      have he : Measure.pi (fun a => pairLaw η l d v T D (p a)) = ν.withDensity Dens :=
        LocalTest.pi_withDensity (fun _ : Fin q => μ.prod μ) (fun a => pairLawDensity η l d v T D (p a))
          (fun a => measurable_pairLawDensity η hl₀ hD (p a))
      rw [← he] at hh
      have hm' : Measurable (fun W => Dens W * G W) := hDens.mul hG
      rw [lintegral_const_mul _ hm']
      calc
        _ = (c ^ q * C) * (∫⁻ W, G W ∂Measure.pi (fun a => pairLaw η l d v T D (p a))) :=
          congrArg (fun x => (c ^ q * C) * x) hh.symm
        _ ≤ (c ^ q * C) * (B * pairScale η d v T D ^ q) :=
          mul_le_mul_right (hcross hl hlt hw hdD hDT hT₁ p) _
        _ = _ := by unfold C p; ac_rfl

private def assembleEquiv (E : Type*) (q : ℕ) : (Fin q → E × E) ≃ (Fin (q * 2) → E) where
  toFun := assemble
  invFun x a := (x (finProdFinEquiv (a, 0)), x (finProdFinEquiv (a, 1)))
  left_inv x := by funext a; simp only [assemble_zero, assemble_one]
  right_inv x := by
    funext i
    obtain ⟨⟨a, k⟩, rfl⟩ := finProdFinEquiv.surjective i
    fin_cases k
    · exact assemble_zero _ _
    · exact assemble_one _ _

private theorem marks_sum {q : ℕ} (l : ℝ≥0∞) (T : ℝ) (Z : Fin (q * 2) → Plane) :
    (∑' β : Fin (q * 2) → lattice l, (∏ i, liftWeight l (1 + T) (Z i) (β i)) *
      ∏ a : Fin q, centreWeight l T
        (liftCentre (1 + T) (Z (finProdFinEquiv (a, 0))) (β (finProdFinEquiv (a, 0))))
        (liftCentre (1 + T) (Z (finProdFinEquiv (a, 1))) (β (finProdFinEquiv (a, 1))))) =
      markProduct l T Z := by
  let S := 1 + T
  let w (a : Fin q) (β : lattice l × lattice l) :=
    liftWeight l S (Z (finProdFinEquiv (a, 0))) β.1 *
      liftWeight l S (Z (finProdFinEquiv (a, 1))) β.2 *
      centreWeight l T (liftCentre S (Z (finProdFinEquiv (a, 0))) β.1)
        (liftCentre S (Z (finProdFinEquiv (a, 1))) β.2)
  calc
    _ = ∑' β : Fin q → lattice l × lattice l, ∏ a, w a (β a) := by
      rw [← (assembleEquiv (lattice l) q).tsum_eq]
      apply tsum_congr
      intro β
      rw [density_on_pairs, ← Finset.prod_mul_distrib]
      simp only [assembleEquiv, Equiv.coe_fn_mk, assemble_zero, assemble_one, w, S]
    _ = _ := by
      rw [KPZ.tsum_prod_fin]
      unfold markProduct
      refine Finset.prod_congr rfl fun a _ => ?_
      unfold w mark
      rw [ENNReal.tsum_prod']
      simp_rw [mul_assoc, ENNReal.tsum_mul_left]
      rfl

/-- Outgoing integral before attraction, with a Gaussian mark for each
designated incoming pair. -/
public theorem exists_outgoing_bound (η : Mollifier) (q : ℕ) (hq : 2 ≤ q) :
    ∃ B : ℝ≥0∞, B < ⊤ ∧ ∀ {l : ℝ≥0∞} {d v T D : ℝ},
      1 ≤ l → l < ⊤ → WeakCoupling η (2 * Real.pi) d v → d ≤ D → D ≤ Real.sqrt T → T ≤ 1 →
      ∀ Z : Fin (q * 2) → Plane,
        (∫⁻ X in cellPi l (q * 2), testWeight η l d v T D X *
          ∏ i, ENNReal.ofReal (transferDensity l 1 (1 + T) (Z i) (X i))) ≤
          B * pairScale η d v T D ^ q * markProduct l T Z := by
  obtain ⟨B, hB, hcentres⟩ := exists_output_centres η q hq
  refine ⟨B, hB, ?_⟩
  intro l d v T D hl hlt hw hdD hDT hT₁ Z
  let S := 1 + T
  let w (β : Fin (q * 2) → lattice l) := ∏ i, liftWeight l S (Z i) (β i)
  let m (β : Fin (q * 2) → lattice l) (i : Fin (q * 2)) := liftCentre S (Z i) (β i)
  let F (β : Fin (q * 2) → lattice l) (X : Fin (q * 2) → Plane) :=
    testWeight η l d v T D X *
      ∏ i, moments_cellHeat l (T / S) (X i - m β i)
  let G (β : Fin (q * 2) → lattice l) :=
    ∏ a : Fin q, centreWeight l T (m β (finProdFinEquiv (a, 0))) (m β (finProdFinEquiv (a, 1)))
  let C := B * pairScale η d v T D ^ q
  let μ : Measure (Fin (q * 2) → Plane) := volume.restrict (cellPi l (q * 2))
  have hl₀ := zero_lt_one.trans_le hl
  have hL := (ENNReal.toReal_pos hl₀.ne' hlt.ne).ne'
  have hD := hw.d_pos.trans_le hdD
  have hT := Real.sqrt_pos.mp (hD.trans_le hDT)
  have ha : 0 < T / S := by dsimp only [S]; positivity
  let : Countable (lattice l) := KPZ.countable_lattice l
  have hm₀ (β : Fin (q * 2) → lattice l) (i : Fin (q * 2)) :
      Measurable (fun X : Fin (q * 2) → Plane => X i - m β i) := by
    exact (measurable_pi_apply i : Measurable (fun X : Fin (q * 2) → Plane => X i)).sub_const (m β i)
  have hF (β : Fin (q * 2) → lattice l) : Measurable (F β) :=
    (measurable_testWeight η hl₀ hD q).mul
      (Finset.measurable_prod _ fun i _ => (measurable_cellHeat l _).comp (hm₀ β i))
  have he (X : Fin (q * 2) → Plane) :
      testWeight η l d v T D X * (∏ i, ENNReal.ofReal (transferDensity l 1 S (Z i) (X i))) =
        ∑' β : Fin (q * 2) → lattice l, w β * F β X := by
    have hsingle (i : Fin (q * 2)) : ENNReal.ofReal (transferDensity l 1 S (Z i) (X i)) =
        ∑' β : lattice l, liftWeight l S (Z i) β *
          moments_cellHeat l (T / S) (X i - liftCentre S (Z i) β) := by
      change ENNReal.ofReal (transferDensity l 1 (1 + T) (Z i) (X i)) = _
      rw [transfer_density_lifts hL hT]
      apply tsum_congr
      intro β
      rw [cellHeat_eq hL ha]
      rfl
    simp_rw [hsingle]
    rw [← KPZ.tsum_prod_fin, ← ENNReal.tsum_mul_left]
    apply tsum_congr
    intro β
    rw [Finset.prod_mul_distrib]
    dsimp only [w, F, m, liftCentre, S]
    ac_rfl
  have hmf (β : Fin (q * 2) → lattice l) : Measurable (fun X => w β * F β X) :=
    (hF β).const_mul (w β)
  change _ ≤ C * markProduct l T Z
  calc
    _ = ∑' β, ∫⁻ X, w β * F β X ∂μ := by
      rw [← lintegral_tsum (fun β => (hmf β).aemeasurable)]
      exact lintegral_congr he
    _ ≤ ∑' β, w β * (C * G β) := by
      apply ENNReal.tsum_le_tsum
      intro β
      rw [lintegral_const_mul _ (hF β)]
      exact mul_le_mul_right (hcentres hl hlt hw hdD hDT hT₁ (m β)) _
    _ = _ := by
      simp_rw [mul_left_comm (w _) C, ENNReal.tsum_mul_left]
      rw [marks_sum]

end KPZ.Designated
