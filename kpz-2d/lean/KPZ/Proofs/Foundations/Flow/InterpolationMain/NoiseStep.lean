module

public import KPZ.Proofs.Foundations.Flow.InterpolationMain.PastCoefficients
public import KPZ.Proofs.Foundations.Flow.InterpolationMain.LinearizedSteps
import KPZ.Proofs.Foundations.Flow.InterpolationMain.TaylorProducts
import KPZ.Proofs.Foundations.Flow.Adapted.JointTime

/-!
# The one-step expansion for the active noise

Here the deterministic test is held fixed across the step. The three
integrated insertions are the interactions within the tuple, with an added
path, and between two added mass paths.
-/

open Filter MeasureTheory ProbabilityTheory Set Asymptotics
open scoped ENNReal

namespace KPZ.Foundations.InterpolationMain

variable {η : Mollifier} {d v : ℝ} {l : ℝ≥0∞}
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {ξ : NoiseSpace l → Ω → ℝ} {k n : ℕ} {T : ℝ}

public theorem noise_step (hξ : IsWhiteNoise l ξ P)
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l) (hT : 0 ≤ T)
    (hc : Continuous (torusPotential η d v l)) {K : ℝ} (hK : 0 ≤ K)
    (hb : ∀ x, 0 ≤ torusPotential η d v l x ∧ torusPotential η d v l x ≤ K)
    (μ : Fin k → Measure Path) [∀ a, IsProbabilityMeasure (μ a)]
    (Λ : Measure (Fin n → Path)) [IsFiniteMeasure Λ]
    {Φ : (Fin k → ℝ) → ℝ} (hf : ContDiffOn ℝ 3 Φ (positiveOrthant k))
    {C : ℝ} {N : ℕ} (hC : 0 ≤ C)
    (hg : ∀ j ≤ 3, ∀ z ∈ positiveOrthant k,
      ‖iteratedFDeriv ℝ j Φ z‖ ≤ C * (1 + ∑ p, (z p + (z p)⁻¹)) ^ N)
    {G : TimeStep T → (Fin n → Path) → ℝ} (hG : ∀ q, Measurable (G q))
    {B : ℝ} (hB : 0 ≤ B) (hGb : ∀ q X, ‖G q X‖ ≤ B)
    {Z : TimeStep T → Ω → ℝ} (hZ : MomentBound P Z (fun _ => 1))
    (hPast : ∀ q, HasPastVersion P ξ q.start (Z q)) :
    let M := massVector η d v ξ μ
    let V := fun t ω => valueCoefficient Φ (M t ω)
    let A := fun q t => testAt η d v ξ t Λ (G q)
    let c := torusPotential η d v l
    let S (q : TimeStep T) {m : ℕ} (X : Fin m → Path) := slabCovariance c q.start q.finish X
    (fun q => (∫ ω, Z q ω * (V q.finish ω * A q q.finish ω - V q.start ω * A q q.start ω) ∂P) -
      ((∫ ω, (Z q ω * V q.start ω) *
        testAt η d v ξ q.start Λ (fun X => G q X * S q X) ω ∂P)
      + (∑ a, ∫ ω, (Z q ω * gradientCoefficient Φ a (M q.start ω)) *
        testAt η d v ξ q.start (appendLaw Λ (μ a))
          (fun X => G q (Fin.init X) *
            (slabCovariance c q.start q.finish X - S q (Fin.init X))) ω ∂P)
      + (∑ a, ∑ b, ∫ ω, (Z q ω * hessianCoefficient Φ a b (M q.start ω) * A q q.start ω) *
        testAt η d v ξ q.start (pairLaw (μ a) (μ b)) (S q) ω ∂P) / 2)) =O[⊤] TimeStep.errorRate := by
  intro M V A c S
  let s := TimeStep.start (T := T)
  let t := TimeStep.finish (T := T)
  let Mₛ := M ∘ s
  let Mₜ := M ∘ t
  let Vₛ := V ∘ s
  let Vₜ := V ∘ t
  let Aₛ (q : TimeStep T) := A q (s q)
  let Aₜ (q : TimeStep T) := A q (t q)
  let D (a : Fin k) (q : TimeStep T) (ω : Ω) := gradientCoefficient Φ a (Mₛ q ω)
  let H (a b : Fin k) (q : TimeStep T) (ω : Ω) := hessianCoefficient Φ a b (Mₛ q ω)
  let Δ (q : TimeStep T) (ω : Ω) (a : Fin k) := Mₜ q ω a - Mₛ q ω a
  let Z₀ (q : TimeStep T) (ω : Ω) := Z q ω * Vₛ q ω
  let Z₁ (a : Fin k) (q : TimeStep T) (ω : Ω) := Z q ω * D a q ω
  let Z₂ (a b : Fin k) (q : TimeStep T) (ω : Ω) := Z q ω * H a b q ω * Aₛ q ω
  have hs (q : TimeStep T) : 0 ≤ s q := q.start_nonneg
  have hst (q : TimeStep T) : s q ≤ t q := q.ordered
  have ht (q : TimeStep T) : t q ≤ T := q.finish_le
  have hsT (q : TimeStep T) : s q ≤ T := (hst q).trans (ht q)
  have ht₀ (q : TimeStep T) : 0 ≤ t q := (hs q).trans (hst q)
  have hw := (jointTime η d v l hd hv hdl Ω ξ hξ.measurable_uncurry 0).1
  let W (p : ℝ × Ω) := M p.1 p.2
  have hmW : Measurable W := measurable_massVector μ hw
  have hm (r : ℝ) : Measurable (M r) := by
    change Measurable (W ∘ Prod.mk r)
    exact hmW.comp measurable_prodMk_left
  have hcoeff {j : ℕ} (hj : j < 3) (w : Fin j → Fin k → ℝ) (hw' : ∀ i, ‖w i‖ ≤ 1) :
      MomentBound P (fun q ω => massCoefficient Φ w (Mₛ q ω)) (fun _ => 1) ∧
      MomentBound P (fun q ω => massCoefficient Φ w (Mₜ q ω)) (fun _ => 1) :=
    ⟨(coefficients_moment_family (η := η) hξ hd hv hdl μ hT hf hC hg hj w hw' hs
      (fun _ => le_rfl) hsT).1,
      (coefficients_moment_family (η := η) hξ hd hv hdl μ hT hf hC hg hj w hw' hs hst ht).1⟩
  have hV : MomentBound P Vₛ (fun _ => 1) ∧ MomentBound P Vₜ (fun _ => 1) :=
    hcoeff (show 0 < 3 by decide) (fun i : Fin 0 => i.elim0) (fun i => i.elim0)
  have hD (a : Fin k) : MomentBound P (D a) (fun _ => 1) :=
    (hcoeff (show 1 < 3 by decide) (fun _ : Fin 1 => Pi.single a 1) (fun _ => by
      rw [Pi.norm_single, norm_one])).1
  have hH (a b : Fin k) : MomentBound P (H a b) (fun _ => 1) :=
    (hcoeff (show 2 < 3 by decide) ![Pi.single a 1, Pi.single b 1] (fun i => by
      fin_cases i <;> simp [Pi.norm_single])).1
  have hTest {r : TimeStep T → ℝ} (hr : ∀ q, s q ≤ r q) (hrT : ∀ q, r q ≤ T) :=
    test_moment_family (η := η) hξ hd hv hdl Λ hT hs hr hrT hG
      (D := fun _ => B) (fun _ => hB) hGb
  have hAₛ : MomentBound P Aₛ (fun _ => 1) :=
    (hTest (r := s) (fun _ => le_rfl) hsT).1.scale_rate
      (D := B.toNNReal) (fun _ => by rw [ENNReal.ofNNReal_toNNReal, mul_one])
  have hAₜ : MomentBound P Aₜ (fun _ => 1) :=
    (hTest hst ht).1.scale_rate (D := B.toNNReal) (fun _ => by rw [ENNReal.ofNNReal_toNNReal, mul_one])
  have hAΔ : MomentBound P (fun q ω => Aₜ q ω - Aₛ q ω)
      (fun q => ENNReal.ofReal (Real.sqrt q.length)) :=
    (hTest hst ht).2.scale_rate (D := B.toNNReal) fun q => by
      rw [ENNReal.ofNNReal_toNNReal, ← ENNReal.ofReal_mul hB]
      exact le_rfl
  obtain ⟨hposₛ, hposₜ, henv, hmΔ⟩ := coordinate_moment_family (η := η) hξ hd hv hdl μ hT hs hst ht
  have hδ (a : Fin k) := (mass_moment_family (η := η) hξ hd hv hdl (μ a) hT hs hst ht).2.2.2
  have eTaylor := weighted_taylor_products hf hC (hg 3 le_rfl)
    (fun q => hm (s q)) (fun q => hm (t q)) hposₛ hposₜ henv hmΔ hδ hZ hAₛ hAₜ hAΔ
    hV.1 hV.2 hD hH
  have hZ₀ : MomentBound P Z₀ (fun _ => 1) := by simpa only [one_mul] using hZ.mul hV.1
  have hZ₁ (a : Fin k) : MomentBound P (Z₁ a) (fun _ => 1) := by
    simpa only [one_mul] using hZ.mul (hD a)
  have hZ₂ (a b : Fin k) : MomentBound P (Z₂ a b) (fun _ => 1) := by
    simpa only [one_mul] using (hZ.mul (hH a b)).mul hAₛ
  have hMass (q : TimeStep T) (a : Fin k) :=
    mass_hasPastVersion hξ hd hv hdl (μ a) (hs q) hw
  have hPast₀ (q : TimeStep T) : HasPastVersion P ξ (s q) (Z₀ q) :=
    (hPast q).mul (massVector_hasPastVersion μ (hMass q)
      (measurable_massCoefficient hf (show 0 ≤ 3 by decide) (fun i : Fin 0 => i.elim0)))
  have hPast₁ (q : TimeStep T) (a : Fin k) : HasPastVersion P ξ (s q) (Z₁ a q) :=
    (hPast q).mul (massVector_hasPastVersion μ (hMass q)
      (measurable_massCoefficient hf (show 1 ≤ 3 by decide) (fun _ : Fin 1 => Pi.single a 1)))
  have hPast₂ (q : TimeStep T) (a b : Fin k) : HasPastVersion P ξ (s q) (Z₂ a b q) :=
    ((hPast q).mul (massVector_hasPastVersion μ (hMass q)
      (measurable_massCoefficient hf (show 2 ≤ 3 by decide) ![Pi.single a 1, Pi.single b 1]))).mul
      (test_hasPastVersion hξ hd hv hdl Λ (hs q) (hG q) (hGb q))
  have mass₄ (a : Fin k) (u : ℝ) (hu : 0 ≤ u) (huT : u ≤ T) :
      MemLp (massAt η d v ξ u (μ a)) 4 P := by
    have h := (mass_moment_family (η := η) (I := Unit) hξ hd hv hdl (μ a) hT
      (s := fun _ => u) (t := fun _ => u) (fun _ => hu) (fun _ => le_rfl) (fun _ => huT)).2.1
    simpa using h.memLp_at (i := ()) ENNReal.one_ne_top (show (1 : ℝ) ≤ 4 by norm_num)
  have hiMass (a : Fin k) (u : ℝ) (hu : 0 ≤ u) (huT : u ≤ T) : ∀ᵐ ω ∂P,
      Integrable (fun X => weight η d v ξ (Icc 0 u) X ω) (μ a) := by
    have h := (mass_moment_family (η := η) (I := Unit) hξ hd hv hdl (μ a) hT
      (s := fun _ => u) (t := fun _ => u) (fun _ => hu) (fun _ => le_rfl) (fun _ => huT)).1 ()
    filter_upwards [h] with ω hω
    by_contra hn
    exact hω.ne' (integral_undef hn)
  let J₀ (q : TimeStep T) (ω : Ω) := Z₀ q ω * (Aₜ q ω - Aₛ q ω)
  let J₁ (a : Fin k) (q : TimeStep T) (ω : Ω) := Z₁ a q ω * (Δ q ω a * Aₜ q ω)
  let J₂ (a b : Fin k) (q : TimeStep T) (ω : Ω) := Z₂ a b q ω * (Δ q ω a * Δ q ω b)
  let K₀ (q : TimeStep T) (ω : Ω) := Z₀ q ω *
    testAt η d v ξ (s q) Λ (fun X => G q X * S q X) ω
  let K₁ (a : Fin k) (q : TimeStep T) (ω : Ω) := Z₁ a q ω *
    testAt η d v ξ (s q) (appendLaw Λ (μ a))
      (fun X => G q (Fin.init X) *
        (slabCovariance c (s q) (t q) X - S q (Fin.init X))) ω
  let K₂ (a b : Fin k) (q : TimeStep T) (ω : Ω) := Z₂ a b q ω *
    testAt η d v ξ (s q) (pairLaw (μ a) (μ b)) (S q) ω
  have e₀ : (fun q => (∫ ω, J₀ q ω ∂P) - ∫ ω, K₀ q ω ∂P) =O[⊤] TimeStep.errorRate := by
    refine (linearize_expm1 hξ hd hv hdl hT hc.measurable hK hb Λ hG hB hGb hZ₀).congr_left fun q => ?_
    have h2 : MemLp (Z₀ q) 2 P := by
      simpa using hZ₀.memLp_at (i := q) ENNReal.one_ne_top (show (1 : ℝ) ≤ 2 by norm_num)
    have h := weighted_test_increment hξ hd hv hdl hc hK hb (hs q) (hst q) Λ (hG q) hB (hGb q)
      (hPast₀ q) h2
    exact congrArg (fun x => x - ∫ ω, K₀ q ω ∂P) h.symm
  have e₁ (a : Fin k) :
      (fun q => (∫ ω, J₁ a q ω ∂P) - ∫ ω, K₁ a q ω ∂P) =O[⊤] TimeStep.errorRate := by
    refine (linearize_exp_difference hξ hd hv hdl hT hc.measurable hK hb (appendLaw Λ (μ a))
      (G := fun q X => G q (Fin.init X)) (fun q => (hG q).comp measurable_init) hB
      (fun q X => hGb q (Fin.init X)) (hZ₁ a)).congr_left fun q => ?_
    have h4 : MemLp (Z₁ a q) 4 P := by
      simpa using (hZ₁ a).memLp_at (i := q) ENNReal.one_ne_top (show (1 : ℝ) ≤ 4 by norm_num)
    have h := weighted_first_mass_increment hξ hd hv hdl hc hK hb (hs q) (hst q)
      Λ (μ a) (hG q) hB (hGb q) (hPast₁ q a) h4 (hMass q a)
      (mass₄ a _ (hs q) (hsT q)) (mass₄ a _ (ht₀ q) (ht q))
      (fun u hu => hiMass a u ((hs q).trans hu.1) (hu.2.trans (ht q)))
    exact congrArg (fun x => x - ∫ ω, K₁ a q ω ∂P) h.symm
  have e₂ (a b : Fin k) :
      (fun q => (∫ ω, J₂ a b q ω ∂P) - ∫ ω, K₂ a b q ω ∂P) =O[⊤] TimeStep.errorRate := by
    refine (linearize_expm1 hξ hd hv hdl hT hc.measurable hK hb (pairLaw (μ a) (μ b))
      (G := fun _ _ => 1) (fun _ => measurable_const) zero_le_one (fun _ _ => norm_one.le)
      (hZ₂ a b)).congr_left fun q => ?_
    have h4 : MemLp (Z₂ a b q) 4 P := by
      simpa using (hZ₂ a b).memLp_at (i := q) ENNReal.one_ne_top (show (1 : ℝ) ≤ 4 by norm_num)
    have h := weighted_second_mass_increment hξ hd hv hdl hc hK hb (hs q) (hst q)
      (μ a) (μ b) (hPast₂ q a b) h4 (hMass q a) (hMass q b)
      (fun u hu => mass₄ a u ((hs q).trans hu.1) (hu.2.trans (ht q)))
      (fun u hu => mass₄ b u ((hs q).trans hu.1) (hu.2.trans (ht q)))
      (measurable_weight_section hw)
      (fun u hu => hiMass a u ((hs q).trans hu.1) (hu.2.trans (ht q)))
      (fun u hu => hiMass b u ((hs q).trans hu.1) (hu.2.trans (ht q)))
    simp only [one_mul]
    exact congrArg (fun x => x - ∫ ω, K₂ a b q ω ∂P) h.symm
  have e₁' := IsBigO.sum (s := Finset.univ) fun a _ => e₁ a
  have e₂' := IsBigO.sum (s := Finset.univ) fun a _ =>
    IsBigO.sum (s := Finset.univ) fun b _ => e₂ a b
  have eT : (fun q => (∫ ω, Z q ω * (Vₜ q ω * Aₜ q ω - Vₛ q ω * Aₛ q ω) ∂P) -
      ((∫ ω, J₀ q ω ∂P) + (∑ a, ∫ ω, J₁ a q ω ∂P) +
        (∑ a, ∑ b, ∫ ω, J₂ a b q ω ∂P) / 2)) =O[⊤] TimeStep.errorRate := by
    simpa only [J₀, J₁, J₂, Z₀, Z₁, Z₂, D, H, Δ, Vₛ, Vₜ, V, Mₛ, Mₜ, Function.comp_apply,
      mul_assoc, mul_left_comm, mul_comm] using eTaylor
  refine (((eT.add e₀).add e₁').add (e₂'.const_mul_left (1 / 2))).congr_left fun q => ?_
  simp only [Finset.sum_apply, Finset.sum_sub_distrib]
  change ((∫ ω, Z q ω * (Vₜ q ω * Aₜ q ω - Vₛ q ω * Aₛ q ω) ∂P) -
      ((∫ ω, J₀ q ω ∂P) + (∑ a, ∫ ω, J₁ a q ω ∂P) +
        (∑ a, ∑ b, ∫ ω, J₂ a b q ω ∂P) / 2)) +
        ((∫ ω, J₀ q ω ∂P) - ∫ ω, K₀ q ω ∂P) +
        ((∑ a, ∫ ω, J₁ a q ω ∂P) - ∑ a, ∫ ω, K₁ a q ω ∂P) +
        (1 / 2) * ((∑ a, ∑ b, ∫ ω, J₂ a b q ω ∂P) -
          ∑ a, ∑ b, ∫ ω, K₂ a b q ω ∂P) =
    (∫ ω, Z q ω * (Vₜ q ω * Aₜ q ω - Vₛ q ω * Aₛ q ω) ∂P) -
      ((∫ ω, K₀ q ω ∂P) + (∑ a, ∫ ω, K₁ a q ω ∂P) + (∑ a, ∑ b, ∫ ω, K₂ a b q ω ∂P) / 2)
  ring

end KPZ.Foundations.InterpolationMain
