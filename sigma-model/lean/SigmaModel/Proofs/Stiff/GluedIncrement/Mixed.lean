module

public import SigmaModel.Proofs.Stiff.GluedIncrement.Sums
public import SigmaModel.Proofs.Stiff.GluedIncrement.Potentials
public import SigmaModel.Statements.Stiff.GridParts

/-!
# `GluedIncrement`, the mixed difference on one graph (P2:L2852–2873)

Four potentials on one set of sites, a common site term and a graph of quadratic growth. The bounds
of the derivatives in the two interpolation parameters and the covariance estimate, put into
`DiskIncrement`, bound the mixed difference of the four free energies.
-/

public section

open MeasureTheory SigmaModel.Compact SigmaModel.Stiff
open scoped NNReal ENNReal

namespace SigmaModel.GluedIncrement

/-- The radii stay admissible when the two thresholds increase. -/
theorem radii_mono {t : Tests} {τ₀ σ₀ τ₁ σ₁ : ℝ} (h : ConditionalRadii t τ₀ σ₀) (hτ : τ₀ ≤ τ₁)
    (hσ : σ₀ ≤ σ₁) : ConditionalRadii t τ₁ σ₁ := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨h1, h2.trans hτ, h3, h4.trans (mul_le_mul_of_nonneg_right hσ h1.le), h5, h6⟩

/-- P2:L2852–2873. The mixed difference of the four free energies. `G t a` is the potential of
endpoint `t` on grid `a`, `J` the common site term, `X` the set where the fields change. -/
theorem mixed_le (hinc : DiskIncrement.Stmt) {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ}
    {σ b : ℝ} (hb : 0 < b) (G : Bool → Bool → EuclidCoords ι d → ℝ) (J : EuclidCoords ι d → ℝ)
    (hJc : ContinuousOn J (diskDomain σ)) (hJ0 : ∀ z ∈ diskDomain σ, 0 ≤ J z)
    (hG : ∀ t a, ContDiffOn ℝ (↑(⊤ : ℕ∞)) (G t a) (diskDomain σ) ∧
      ∃ K : ℝ, ∀ z ∈ diskDomain σ, |G t a z| ≤ K ∧ ∀ x, ‖euclidSite (euclidGrad (G t a) z) x‖ ≤ K)
    (hpos : ∀ t a, 0 < diskPartition σ b (fun z => G t a z + J z))
    (Γ : SimpleGraph ι) (hconn : Γ.Connected) {C : ℕ}
    (hgrowth : ∀ (l : ℕ) (z : ι), Nat.card {y : ι // Γ.edist z y ≤ l} ≤ C * (1 + l) ^ 2)
    {X : Finset ι} (hX : X.Nonempty) {L s : ℕ} (hL : 0 < L) {γ κ C₀ CF CN R : ℝ} (hγ : 0 < γ)
    (hκ : 4 * γ ≤ κ) (hC₀ : 0 ≤ C₀) (hCF : 0 ≤ CF) (hCN : 0 ≤ CN) (hR : 1 ≤ R)
    (huv : ∀ z ∈ diskDomain σ,
      |G true true z - G true false z - G false true z + G false false z| ≤
        CF * X.card * Real.exp (-(γ * s) / 10))
    (hfield : ∀ z ∈ diskDomain σ, ∀ (a : Bool) (x : ι) (l : ℕ), (∀ y ∈ X, l ≤ Γ.dist x y) →
      ‖euclidSite (euclidGrad (fun z => G true a z - G false a z) z) x‖ ≤
        CF * Real.exp (-4 * γ * l / L))
    (hnoise : ∀ z ∈ diskDomain σ, ∀ (t : Bool) (x : ι),
      ‖euclidSite (euclidGrad (fun z => G t true z - G t false z) z) x‖ ≤ CN * R ∧
      ((∃ y ∈ X, 20 * Γ.dist x y ≤ L * s) →
        ‖euclidSite (euclidGrad (fun z => G t true z - G t false z) z) x‖ ≤
          CN * R * Real.exp (-2 * γ * s)))
    (hcov : ∀ u v : ℝ, 0 ≤ u → u ≤ 1 → 0 ≤ v → v ≤ 1 →
      let μ := diskLaw σ b (fun z => diskMix G u v z + J z)
      IsProbabilityMeasure μ ∧
      ∀ f h : EuclidCoords ι d → ℝ,
        ContDiffOn ℝ (↑(⊤ : ℕ∞)) f (diskDomain σ) →
        ContDiffOn ℝ (↑(⊤ : ℕ∞)) h (diskDomain σ) →
        (∃ C : ℝ, ∀ z ∈ diskDomain σ, |f z| + |h z| ≤ C ∧
          ∀ x, ‖euclidSite (euclidGrad f z) x‖ + ‖euclidSite (euclidGrad h z) x‖ ≤ C) →
        b * |euclidCov μ f h| ≤ C₀ * (L : ℝ) ^ 2 * ∑ x, ∑ y,
          Real.exp (-κ * Γ.dist x y / L) *
            euclidLp μ 2 (fun z => euclidSite (euclidGrad f z) x) *
            euclidLp μ 2 (fun z => euclidSite (euclidGrad h z) y)) :
    let F := fun t a => Real.log (diskPartition σ b (fun z => G t a z + J z)) / b
    |(F true true - F false true) - (F true false - F false false)| ≤
      CF * (1 + C₀ * (L : ℝ) ^ 2 * CN * (C * growthSum (2 * γ / L)) ^ 2) * R * X.card *
        Real.exp (-(γ * s) / 10) := by
  set S : ℝ := C * growthSum (2 * γ / L) with hS
  set E : ℝ := Real.exp (-(γ * s) / 10) with hE
  have hE0 : 0 < E := Real.exp_pos _
  have hR0 : 0 ≤ R := zero_le_one.trans hR
  have hopen := isOpen_diskDomain (ι := ι) (d := d) σ
  have hmeas := hopen.measurableSet
  have hdiff : ∀ t a, ∀ z ∈ diskDomain σ, DifferentiableAt ℝ (G t a) z := fun t a z hz =>
    ((hG t a).1.differentiableOn (by simp) z hz).differentiableAt (hopen.mem_nhds hz)
  have hbound : ∃ K : ℝ, 0 ≤ K ∧ ∀ t a, ∀ z ∈ diskDomain σ,
      |G t a z| ≤ K ∧ ∀ x, ‖euclidSite (euclidGrad (G t a) z) x‖ ≤ K := by
    choose K hK using fun t a => (hG t a).2
    refine ⟨∑ t, ∑ a, |K t a|,
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _, fun t a z hz => ?_⟩
    have h1 : K t a ≤ ∑ t, ∑ a, |K t a| :=
      (le_abs_self _).trans <| (Finset.single_le_sum (f := fun a => |K t a|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ a)).trans <|
        Finset.single_le_sum (f := fun t => ∑ a, |K t a|)
          (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ t)
    exact ⟨(hK t a z hz).1.trans h1, fun x => ((hK t a z hz).2 x).trans h1⟩
  obtain ⟨K, hK0, hK⟩ := hbound
  -- the four integrals converge
  have hint : ∀ t a, IntegrableOn (fun z => Real.exp (-b * (G t a z + J z))) (diskDomain σ) := by
    intro t a
    refine IntegrableOn.of_bound (volume_diskDomain_lt_top σ) ?_ (Real.exp (b * K)) ?_
    · exact (Real.continuous_exp.comp_continuousOn
        (continuousOn_const.mul ((hG t a).1.continuousOn.add hJc))).aestronglyMeasurable hmeas
    · filter_upwards [ae_restrict_mem hmeas] with z hz
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
      have h1 := (abs_le.1 (hK t a z hz).1).1
      have h2 := hJ0 z hz
      have := mul_le_mul_of_nonneg_left (show -K ≤ G t a z + J z by linarith) hb.le
      linarith
  have hX1 : 0 ≤ CF * X.card * E := mul_nonneg (mul_nonneg hCF (Nat.cast_nonneg _)) hE0.le
  have hX2 : 0 ≤ C₀ * (L : ℝ) ^ 2 * (CF * CN * R * E * (X.card * S ^ 2)) := by positivity
  refine (hinc ι d σ b _ _ hb hX1 hX2 G J
    (fun t a => ⟨(hG t a).1.continuousOn, K, fun z hz => (hK t a z hz).1⟩)
    (hJc.aestronglyMeasurable hmeas) (fun t a => ⟨hint t a, hpos t a⟩) huv ?_).trans ?_
  swap
  · have h1 : 0 ≤ CF * X.card * E * (R - 1) := mul_nonneg hX1 (by linarith)
    linear_combination h1
  intro u v hu hu1 hv hv1
  obtain ⟨hprob, hc⟩ := hcov u v hu hu1 hv hv1
  set μ := diskLaw σ b (fun z => diskMix G u v z + J z) with hμ
  set Gu : EuclidCoords ι d → ℝ := fun z =>
    (1 - v) * (G true false z - G false false z) + v * (G true true z - G false true z) with hGu
  set Gv : EuclidCoords ι d → ℝ := fun z =>
    (1 - u) * (G false true z - G false false z) + u * (G true true z - G true false z) with hGv
  have hfd : ∀ a, ∀ z ∈ diskDomain σ,
      DifferentiableAt ℝ (fun z => G true a z - G false a z) z := fun a z hz =>
    (hdiff true a z hz).sub (hdiff false a z hz)
  have hnd : ∀ t, ∀ z ∈ diskDomain σ,
      DifferentiableAt ℝ (fun z => G t true z - G t false z) z := fun t z hz =>
    (hdiff t true z hz).sub (hdiff t false z hz)
  have h2K : ∀ t a t' a', ∀ z ∈ diskDomain σ, ∀ x,
      ‖euclidSite (euclidGrad (fun z => G t a z - G t' a' z) z) x‖ ≤ 2 * K := by
    intro t a t' a' z hz x
    refine (norm_siteGrad_sub_le (hdiff t a z hz) (hdiff t' a' z hz) x).trans ?_
    linarith [(hK t a z hz).2 x, (hK t' a' z hz).2 x]
  have habs : ∀ w : ℝ, 0 ≤ w → w ≤ 1 → ∀ t a t' a' t'' a'' t₃ a₃, ∀ z ∈ diskDomain σ,
      |(1 - w) * (G t a z - G t' a' z) + w * (G t'' a'' z - G t₃ a₃ z)| ≤ 2 * K := by
    intro w hw hw1 t a t' a' t'' a'' t₃ a₃ z hz
    have h1 : |G t a z - G t' a' z| ≤ 2 * K :=
      (abs_sub _ _).trans (by linarith [(hK t a z hz).1, (hK t' a' z hz).1])
    have h2 : |G t'' a'' z - G t₃ a₃ z| ≤ 2 * K :=
      (abs_sub _ _).trans (by linarith [(hK t'' a'' z hz).1, (hK t₃ a₃ z hz).1])
    have h0 : 0 ≤ 1 - w := by linarith
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg h0, abs_of_nonneg hw]
    have := mul_le_mul_of_nonneg_left h1 h0
    have := mul_le_mul_of_nonneg_left h2 hw
    linarith
  have hGus : ContDiffOn ℝ (↑(⊤ : ℕ∞)) Gu (diskDomain σ) :=
    (contDiffOn_const.mul ((hG true false).1.sub (hG false false).1)).add
      (contDiffOn_const.mul ((hG true true).1.sub (hG false true).1))
  have hGvs : ContDiffOn ℝ (↑(⊤ : ℕ∞)) Gv (diskDomain σ) :=
    (contDiffOn_const.mul ((hG false true).1.sub (hG false false).1)).add
      (contDiffOn_const.mul ((hG true true).1.sub (hG true false).1))
  have hGub : ∀ z ∈ diskDomain σ, ∀ x, ∀ M : ℝ,
      (∀ a, ‖euclidSite (euclidGrad (fun z => G true a z - G false a z) z) x‖ ≤ M) →
      ‖euclidSite (euclidGrad Gu z) x‖ ≤ M := fun z hz x M h =>
    norm_siteGrad_combo (hfd false z hz) (hfd true z hz) hv hv1 x (h false) (h true)
  have hGvb : ∀ z ∈ diskDomain σ, ∀ x, ∀ M : ℝ,
      (∀ t, ‖euclidSite (euclidGrad (fun z => G t true z - G t false z) z) x‖ ≤ M) →
      ‖euclidSite (euclidGrad Gv z) x‖ ≤ M := fun z hz x M h =>
    norm_siteGrad_combo (hnd false z hz) (hnd true z hz) hu hu1 x (h false) (h true)
  have htests : ∃ C : ℝ, ∀ z ∈ diskDomain σ, |Gu z| + |Gv z| ≤ C ∧
      ∀ x, ‖euclidSite (euclidGrad Gu z) x‖ + ‖euclidSite (euclidGrad Gv z) x‖ ≤ C := by
    refine ⟨4 * K, fun z hz => ⟨?_, fun x => ?_⟩⟩
    · have h1 : |Gu z| ≤ 2 * K := habs v hv hv1 _ _ _ _ _ _ _ _ z hz
      have h2 : |Gv z| ≤ 2 * K := habs u hu hu1 _ _ _ _ _ _ _ _ z hz
      linarith
    · have h1 := hGub z hz x (2 * K) fun a => h2K _ _ _ _ z hz x
      have h2 := hGvb z hz x (2 * K) fun t => h2K _ _ _ _ z hz x
      linarith
  refine (hc Gu Gv hGus hGvs htests).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  refine sum_kernel_le hconn hgrowth hX hL hγ hκ hCF hCN hR
    (fun x => euclidLp μ 2 (fun z => euclidSite (euclidGrad Gu z) x))
    (fun y => euclidLp μ 2 (fun z => euclidSite (euclidGrad Gv z) y))
    (fun _ => ENNReal.toReal_nonneg) (fun x l hl => ?_) (fun y => ?_) (fun y hy => ?_)
  · exact euclidLp_siteGrad_le (mul_nonneg hCF (Real.exp_pos _).le) x fun z hz =>
      hGub z hz x _ fun a => hfield z hz a x l hl
  · exact euclidLp_siteGrad_le (mul_nonneg hCN hR0) y fun z hz =>
      hGvb z hz y _ fun t => (hnoise z hz t y).1
  · exact euclidLp_siteGrad_le (mul_nonneg (mul_nonneg hCN hR0) (Real.exp_pos _).le) y fun z hz =>
      hGvb z hz y _ fun t => (hnoise z hz t y).2 hy

end SigmaModel.GluedIncrement
