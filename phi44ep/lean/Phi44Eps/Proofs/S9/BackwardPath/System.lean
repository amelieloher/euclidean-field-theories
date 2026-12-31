module

public import Phi44Eps.Statements.S9.BackwardPath
public import Phi44Eps.Proofs.S9.BackwardPath.Rates

/-!
# The two systems of the backward path

`IsSystem` collects what the proof of the paper's Lemma 9.11 uses of the systems of the two situations (`paper/phi44eps.tex`, lines 3202–3247): the drift is a sum over lattices with the kernel `Q_u/u` and the means `m`; the kernel
`L_u/u = Q_u G_u(0)/u` has the rate `β/u` with the weight `e^{c|x-y|/u}`; and `Q_u` is the restriction of a kernel on `ℝ³` whose derivatives of order `k ≤ 2` are bounded by `u^{-k}` times an envelope with the same decay.
`IsCoeff W F` says that `F_u(j)` is dominated by `κ G_u κ |W_u|`. The drift along a path and the response are the sums `∑_j q_u(x,j) F_u(j)` with such coefficients.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.BackPath

open PathPosed

variable {X I : Type}

/-- The properties of the systems. -/
structure IsSystem [Fintype I] (B : BackwardSystem X) (ε c β C' a b C₀ : ℝ) (p : I × Site → Space) (ρ : I × Site → X) (κ : I → ℝ) (q : ℝ → X → I × Site → ℝ) (qb : X → I × Site → ℝ≥0∞) (Gb : I → Site → ℝ≥0∞)
    (m : I → ℝ → Field → Site → ℝ) (cv : I → ℝ → Field → Site → Site → ℝ) (G : ℝ → I → Site → ℝ≥0∞) (Q : ℝ → Space → I × Site → ℝ) : Prop where
  data : IsDriftData (fun x => 1 + ‖B.pos x‖) a b ρ q qb Gb m cv
  fam : ∀ u ∈ Icc a b, ∀ i, IsMeanFamily u u (G u i) (m i) (cv i)
  drift : ∀ u h x, B.drift u h x / u = sumDrift ρ κ q m u h x
  response : ∀ u h v x, B.response u h v x / u = sumResponse ρ κ q cv u h v x
  pos : ∀ j, B.pos (ρ j) = p j
  rate : IsRate B.pos p c β a b fun u => driftMajorant κ (fun x j => ENNReal.ofReal |q u x j|) (G u)
  rate' : IsRate (fun ξ : Space => ξ) p c C' a b fun u => driftMajorant κ (envelope p ε C₀ u) (G u)
  ext : ∀ u ∈ Icc a b, ∀ x j, Q u (B.pos x) j = q u x j
  smooth : ∀ u ∈ Icc a b, ∀ j, ContDiff ℝ 2 fun ξ => Q u ξ j
  jet : ∀ u ∈ Icc a b, ∀ ξ j, ∀ k ≤ 2, ENNReal.ofReal ‖iteratedFDeriv ℝ k (fun ξ => Q u ξ j) ξ‖ ≤ ENNReal.ofReal (u⁻¹ ^ k) * envelope p ε C₀ u ξ j
  cont : ∀ ξ j, ContinuousOn (fun u => Q u ξ j) (Icc a b)

/-- The coefficients `F` are dominated by `κ G κ |W|`. -/
structure IsCoeff (κ : I → ℝ) (ρ : I × Site → X) (G : ℝ → I → Site → ℝ≥0∞) (a b : ℝ) (W : ℝ → X → ℝ) (F : ℝ → I × Site → ℝ) : Prop where
  bound : ∀ u ∈ Icc a b, ∀ i z, ENNReal.ofReal |F u (i, z)| ≤ ENNReal.ofReal |κ i| * ∑' y, G u i (y - z) * (ENNReal.ofReal |κ i| * ENNReal.ofReal |W u (ρ (i, y))|)
  meas : ∀ j, AEStronglyMeasurable (fun u => F u j) (volume.restrict (Icc a b))

theorem ofReal_abs_mul (s t : ℝ) : ENNReal.ofReal |s * t| = ENNReal.ofReal |s| * ENNReal.ofReal |t| := by
  rw [abs_mul, ENNReal.ofReal_mul (abs_nonneg s)]

theorem summable_of_ofReal {ι : Type} {f : ι → ℝ} (h : ∑' i, ENNReal.ofReal |f i| ≠ ⊤) : Summable f :=
  Summable.of_enorm (by simpa only [Real.enorm_eq_ofReal_abs] using h)

theorem ofReal_abs_tsum_le {ι : Type} (f : ι → ℝ) : ENNReal.ofReal |∑' i, f i| ≤ ∑' i, ENNReal.ofReal |f i| := by
  simpa only [Real.enorm_eq_ofReal_abs] using enorm_tsum_le_tsum_enorm (f := f)

private theorem aestronglyMeasurable_tsum {ι : Type} [Countable ι] {μ : Measure ℝ} {F : ι → ℝ → ℝ} (hF : ∀ i, AEStronglyMeasurable (F i) μ)
    (hs : ∀ᵐ u ∂μ, Summable fun i => F i u) : AEStronglyMeasurable (fun u => ∑' i, F i u) μ :=
  aestronglyMeasurable_of_tendsto_ae atTop (f := fun (s : Finset ι) u => ∑ i ∈ s, F i u) (fun s => Finset.aestronglyMeasurable_fun_sum s fun i _ => hF i)
    (hs.mono fun _ h => h.hasSum)

/-- The kernel `k G`, applied to a function. -/
theorem tsum_majorant {Z : Type} (κ : I → ℝ) (k : Z → I × Site → ℝ≥0∞) (G : I → Site → ℝ≥0∞) (x : Z) (i : I) (e : Site → ℝ≥0∞) :
    ∑' z, k x (i, z) * (ENNReal.ofReal |κ i| * ∑' y, G i (y - z) * (ENNReal.ofReal |κ i| * e y)) = ∑' y, driftMajorant κ k G x (i, y) * e y := by
  simp only [driftMajorant, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_right]
  rw [ENNReal.tsum_comm]
  exact tsum_congr fun y => tsum_congr fun z => by ring

section Coeff

variable {κ : I → ℝ} {ρ : I × Site → X} {G : ℝ → I → Site → ℝ≥0∞} {a b : ℝ} {W : ℝ → X → ℝ} {F : ℝ → I × Site → ℝ}

/-- The sums of the coefficients against a kernel `k` are dominated by the sums of `|W|` against `k κ G κ`. -/
theorem IsCoeff.tsum_le (hF : IsCoeff κ ρ G a b W F) {Z : Type} (k : Z → I × Site → ℝ≥0∞) {u : ℝ} (hu : u ∈ Icc a b) (x : Z) :
    ∑' j, k x j * ENNReal.ofReal |F u j| ≤ ∑' y, driftMajorant κ k (G u) x y * ENNReal.ofReal |W u (ρ y)| := by
  rw [ENNReal.tsum_prod', ENNReal.tsum_prod']
  refine ENNReal.tsum_le_tsum fun i => ?_
  rw [← tsum_majorant κ k (G u) x i fun y => ENNReal.ofReal |W u (ρ (i, y))|]
  exact ENNReal.tsum_le_tsum fun z => mul_le_mul_right (hF.bound u hu i z) _

end Coeff

/-- Sums over `y` against a kernel with a rate are finite for functions of linear growth. -/
theorem IsRate.tsum_growth_le {Z Y : Type} {pos : Z → Space} {η : Y → Space} {c β a b : ℝ} {L : ℝ → Z → Y → ℝ≥0∞} (hL : IsRate pos η c β a b L) (hc : 0 < c) (ha : 0 < a) {A : ℝ} (hA : 0 ≤ A) {w : ℝ → Y → ℝ}
    (hw : ∀ u ∈ Icc a b, ∀ y, |w u y| ≤ A * (1 + ‖η y‖)) {u : ℝ} (hu : u ∈ Icc a b) (x : Z) :
    ∑' y, L u x y * ENNReal.ofReal |w u y| ≤ ENNReal.ofReal (β / u * (A * (1 + b / c) * (1 + c * ‖pos x - 0‖ / u))) := by
  have hu0 := ha.trans_le hu.1
  have hb0 := hu0.trans_le hu.2
  refine le_trans (ENNReal.tsum_le_tsum fun y => mul_le_mul_right (ENNReal.ofReal_le_ofReal ?_) _) (hL.tsum_le hu ((slow_one_add hc.le hu0 0).const_mul (A := A * (1 + b / c)) (by positivity)) x)
  refine (hw u hu y).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hA
  rw [sub_zero]
  have h1 : ‖η y‖ ≤ b / c * (c * ‖η y‖ / u) := by
    have e1 : b / c * (c * ‖η y‖ / u) = b / u * ‖η y‖ := by field_simp
    rw [e1]
    exact le_mul_of_one_le_left (norm_nonneg _) ((one_le_div hu0).2 hu.2)
  have h2 : 0 ≤ c * ‖η y‖ / u := by positivity
  have h3 : 0 ≤ b / c := by positivity
  nlinarith

section System

variable [Fintype I] {B : BackwardSystem X} {ε c β C' a b C₀ : ℝ} {p : I × Site → Space} {ρ : I × Site → X} {κ : I → ℝ} {q : ℝ → X → I × Site → ℝ} {qb : X → I × Site → ℝ≥0∞} {Gb : I → Site → ℝ≥0∞}
  {m : I → ℝ → Field → Site → ℝ} {cv : I → ℝ → Field → Site → Site → ℝ} {G : ℝ → I → Site → ℝ≥0∞} {Q : ℝ → Space → I × Site → ℝ}

/-- The sums over `j` against `q` are finite. -/
theorem IsSystem.tsum_ne_top (H : IsSystem B ε c β C' a b C₀ p ρ κ q qb Gb m cv G Q) (hc : 0 < c) (ha : 0 < a) {W : ℝ → X → ℝ} (hW : Regular (fun x => 1 + ‖B.pos x‖) a b W) {u : ℝ} (hu : u ∈ Icc a b) (x : X) :
    ∑' y, driftMajorant κ (fun x j => ENNReal.ofReal |q u x j|) (G u) x y * ENNReal.ofReal |W u (ρ y)| ≠ ⊤ := by
  obtain ⟨A, hA⟩ := hW.growth
  refine ne_top_of_le_ne_top ENNReal.ofReal_ne_top (H.rate.tsum_growth_le hc ha (abs_nonneg A) (w := fun u y => W u (ρ y)) (fun u hu y => ?_) hu x)
  rw [← H.pos y]
  exact (hA u hu _).trans (mul_le_mul_of_nonneg_right (le_abs_self A) (by positivity))

theorem IsCoeff.summable (H : IsSystem B ε c β C' a b C₀ p ρ κ q qb Gb m cv G Q) (hc : 0 < c) (ha : 0 < a) {W : ℝ → X → ℝ} (hW : Regular (fun x => 1 + ‖B.pos x‖) a b W) {F : ℝ → I × Site → ℝ} (hF : IsCoeff κ ρ G a b W F)
    {u : ℝ} (hu : u ∈ Icc a b) (x : X) : Summable fun j => q u x j * F u j := by
  refine summable_of_ofReal (ne_top_of_le_ne_top (H.tsum_ne_top hc ha hW hu x) ?_)
  simp only [ofReal_abs_mul]
  exact hF.tsum_le (fun x j => ENNReal.ofReal |q u x j|) hu x

omit [Fintype I] in
/-- `|∑_j q F| ≤ L|W|`. -/
theorem IsCoeff.ofReal_abs_le {W : ℝ → X → ℝ} {F : ℝ → I × Site → ℝ} (hF : IsCoeff κ ρ G a b W F) {u : ℝ} (hu : u ∈ Icc a b) (x : X) :
    ENNReal.ofReal |∑' j, q u x j * F u j| ≤ ∑' y, driftMajorant κ (fun x j => ENNReal.ofReal |q u x j|) (G u) x y * ENNReal.ofReal |W u (ρ y)| := by
  refine (ofReal_abs_tsum_le _).trans ?_
  simp only [ofReal_abs_mul]
  exact hF.tsum_le (fun x j => ENNReal.ofReal |q u x j|) hu x

/-- The coefficients of the drift along a path. -/
theorem IsSystem.isCoeff_drift (H : IsSystem B ε c β C' a b C₀ p ρ κ q qb Gb m cv G Q) {U : ℝ → X → ℝ} (hU : Regular (fun x => 1 + ‖B.pos x‖) a b U) :
    IsCoeff κ ρ G a b U fun u j => κ j.1 * m j.1 u (lawSource ρ κ j.1 (U u)) j.2 := by
  refine ⟨fun u hu i z => ?_, fun j => ((H.data.fam j.1).meas_mean _ (H.data.regular_source hU j.1) j.2).const_mul _⟩
  rw [ofReal_abs_mul]
  refine mul_le_mul_right ?_ _
  have h := (H.fam u hu i).lip u ⟨le_rfl, le_rfl⟩ _ 0 (H.data.grows_source (κ := κ) (hU.grows hu) i) grows_zero z
  rw [(H.fam u hu i).zero u ⟨le_rfl, le_rfl⟩, sub_zero] at h
  refine h.trans_eq (tsum_congr fun y => ?_)
  rw [Pi.zero_apply, sub_zero, lawSource, ofReal_abs_mul]

theorem IsSystem.drift_eq (H : IsSystem B ε c β C' a b C₀ p ρ κ q qb Gb m cv G Q) (hc : 0 < c) (ha : 0 < a) {U : ℝ → X → ℝ} (hU : Regular (fun x => 1 + ‖B.pos x‖) a b U) {u : ℝ} (hu : u ∈ Icc a b) (x : X) :
    B.drift u (U u) x / u = ∑' j : I × Site, q u x j * (κ j.1 * m j.1 u (lawSource ρ κ j.1 (U u)) j.2) := by
  rw [H.drift, (IsCoeff.summable H hc ha hU (H.isCoeff_drift hU) hu x).tsum_prod, tsum_fintype]
  rfl

/-- The coefficients of the response. -/
theorem IsSystem.isCoeff_response (H : IsSystem B ε c β C' a b C₀ p ρ κ q qb Gb m cv G Q) {U V : ℝ → X → ℝ} (hU : Regular (fun x => 1 + ‖B.pos x‖) a b U) (hV : Regular (fun x => 1 + ‖B.pos x‖) a b V) :
    IsCoeff κ ρ G a b V fun u j => ∑' y, κ j.1 * cv j.1 u (lawSource ρ κ j.1 (U u)) j.2 y * lawSource ρ κ j.1 (V u) y := by
  have h1 {u : ℝ} (hu : u ∈ Icc a b) (i : I) (z y : Site) : ENNReal.ofReal |κ i * cv i u (lawSource ρ κ i (U u)) z y * lawSource ρ κ i (V u) y| ≤
      ENNReal.ofReal |κ i| * (G u i (y - z) * (ENNReal.ofReal |κ i| * ENNReal.ofReal |V u (ρ (i, y))|)) := by
    rw [ofReal_abs_mul, ofReal_abs_mul, mul_assoc, lawSource, ofReal_abs_mul]
    exact mul_le_mul_right (mul_le_mul_left ((H.fam u hu i).cov u ⟨le_rfl, le_rfl⟩ _ (H.data.grows_source (hU.grows hu) i) z y) _) _
  refine ⟨fun u hu i z => ?_, fun j => aestronglyMeasurable_tsum (fun y => (((H.data.fam j.1).meas_cov _ (H.data.regular_source hU j.1) j.2 y).const_mul _).mul
    (((H.data.regular_source hV j.1).continuousOn y).aestronglyMeasurable measurableSet_Icc)) ?_⟩
  · refine (ofReal_abs_tsum_le _).trans ((ENNReal.tsum_le_tsum fun y => h1 hu i z y).trans ?_)
    rw [ENNReal.tsum_mul_left]
  · refine (ae_restrict_iff' measurableSet_Icc).2 (.of_forall fun u hu => summable_of_ofReal ?_)
    obtain ⟨K, hK, hm⟩ := (H.fam u hu j.1).mass
    obtain ⟨A, hA⟩ := H.data.grows_source (κ := κ) (hV.grows hu) j.1
    refine ne_top_of_le_ne_top (b := ENNReal.ofReal |κ j.1| * (ENNReal.ofReal K * ENNReal.ofReal (|A| * siteWeight j.2))) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top))
      ((ENNReal.tsum_le_tsum fun y => h1 hu j.1 j.2 y).trans ?_)
    rw [ENNReal.tsum_mul_left]
    refine mul_le_mul_right ?_ _
    calc _ ≤ ∑' y, G u j.1 (y - j.2) * ENNReal.ofReal (siteWeight (y - j.2)) * ENNReal.ofReal (|A| * siteWeight j.2) := by
          refine ENNReal.tsum_le_tsum fun y => ?_
          rw [mul_assoc, ← ENNReal.ofReal_mul (siteWeight_pos _).le, ← ofReal_abs_mul]
          refine mul_le_mul_right (ENNReal.ofReal_le_ofReal ((hA y).trans ?_)) _
          have h2 : siteWeight y ≤ siteWeight (y - j.2) * siteWeight j.2 := by
            have h3 : siteNorm y ≤ siteNorm (y - j.2) + siteNorm j.2 := by
              have e : siteToSpace y = siteToSpace (y - j.2) + siteToSpace j.2 := by
                ext k
                simp [siteToSpace]
              rw [siteNorm, e]
              exact norm_add_le _ _
            have h4 : 0 ≤ siteNorm (y - j.2) := norm_nonneg _
            have h5 : 0 ≤ siteNorm j.2 := norm_nonneg _
            unfold siteWeight
            nlinarith
          have h6 := siteWeight_pos y
          calc _ ≤ |A| * (siteWeight (y - j.2) * siteWeight j.2) := mul_le_mul (le_abs_self A) h2 h6.le (abs_nonneg A)
            _ = _ := by ring
      _ = (∑' y, G u j.1 y * ENNReal.ofReal (siteWeight y)) * ENNReal.ofReal (|A| * siteWeight j.2) := by
          rw [ENNReal.tsum_mul_right]
          congr 1
          exact (Equiv.subRight j.2).tsum_eq fun y => G u j.1 y * ENNReal.ofReal (siteWeight y)
      _ ≤ _ := mul_le_mul_left hm _

theorem IsSystem.response_eq (H : IsSystem B ε c β C' a b C₀ p ρ κ q qb Gb m cv G Q) (hc : 0 < c) (ha : 0 < a) {U V : ℝ → X → ℝ} (hU : Regular (fun x => 1 + ‖B.pos x‖) a b U) (hV : Regular (fun x => 1 + ‖B.pos x‖) a b V)
    {u : ℝ} (hu : u ∈ Icc a b) (x : X) :
    B.response u (U u) (V u) x / u = ∑' j : I × Site, q u x j * ∑' y, κ j.1 * cv j.1 u (lawSource ρ κ j.1 (U u)) j.2 y * lawSource ρ κ j.1 (V u) y := by
  rw [H.response, (IsCoeff.summable H hc ha hV (H.isCoeff_response hU hV) hu x).tsum_prod, tsum_fintype, sumResponse]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hs : Summable fun p : Site × Site => q u x (i, p.1) * (κ i * cv i u (lawSource ρ κ i (U u)) p.1 p.2 * lawSource ρ κ i (V u) p.2) := by
    refine summable_of_ofReal (ne_top_of_le_ne_top (H.tsum_ne_top hc ha hV hu x) ?_)
    rw [ENNReal.tsum_prod', ENNReal.tsum_prod']
    refine le_trans ?_ (ENNReal.le_tsum i)
    rw [← tsum_majorant κ (fun x j => ENNReal.ofReal |q u x j|) (G u) x i fun y => ENNReal.ofReal |V u (ρ (i, y))|]
    refine ENNReal.tsum_le_tsum fun z => ?_
    simp only [ofReal_abs_mul, ENNReal.tsum_mul_left, mul_assoc]
    refine mul_le_mul_right (mul_le_mul_right (ENNReal.tsum_le_tsum fun y => ?_) _) _
    rw [lawSource, ofReal_abs_mul]
    exact mul_le_mul_left ((H.fam u hu i).cov u ⟨le_rfl, le_rfl⟩ _ (H.data.grows_source (hU.grows hu) i) z y) _
  rw [hs.tsum_prod]
  refine tsum_congr fun z => ?_
  dsimp only
  exact tsum_mul_left

end System

end Phi44Eps.Proofs.BackPath
