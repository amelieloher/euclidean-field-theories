module

public import SigmaModel.Proofs.Point.WaveLayer.FibreWave
public import SigmaModel.Proofs.Point.WaveLayer.ShiftedTail
public import SigmaModel.Proofs.Point.WaveLayer.SiteMask
public import SigmaModel.Proofs.Point.WaveLayer.SourceDense
public import SigmaModel.Proofs.Screen.Wave.Projection
public import SigmaModel.Proofs.Tools.SphereBasics.PairPotential

/-! The finite source propagation estimate of RangeWaveLayer, L7423–L7427. -/

public section

open MeasureTheory
open scoped ENat ENNReal
namespace SigmaModel.WaveLayer

open Bg FormCalc Penalty ScreenWaveProof

variable {ι : Type} [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] {n : ℕ}
    {ν : Measure (Config ι n)} [IsFiniteMeasure ν]

local notation "T" => FormSp ℂ ν 1
local notation "V" => WithLp 2 (FunL2 ν × FormL2 ν)
local notation "pair" => WithLp.toLp 2

/- Found once: each search for this instance takes more than a second. -/
omit [MeasurableSpace ι] [MeasurableSingletonClass ι] [IsFiniteMeasure ν] in
private theorem retained_hasProjection (s : Set ι) :
    (retained (ν := ν) s).HasOrthogonalProjection := inferInstance

attribute [local instance] retained_hasProjection

omit [MeasurableSpace ι] [MeasurableSingletonClass ι] [IsFiniteMeasure ν] in
private theorem label_zero (ρ : ι → ℕ∞) :
    IsLabelMul (fun l => if ρ (l 0) = 0 then 1 else 0) (0 : T) 0 := by
  filter_upwards [Lp.coeFn_zero (Arr ℂ ι n 1) 2 ν] with q hq I
  change (0 : Lp (Arr ℂ ι n 1) 2 ν) q I = _
  rw [show (0 : T).val = 0 from rfl, hq]
  simp

omit [IsFiniteMeasure ν] in
private theorem supported_velocity (ρ : ι → ℕ∞) (S : Finset ι)
    (hS : ∀ x ∈ S, ρ x = 0) (d : T)
    (hd : ∀ᵐ z ∂ν.prod Measure.count, z.2 ∉ S → siteEmbedding d z = 0)
    (c : ℂ) :
    IsLabelMul (fun l => if ρ (l 0) = 0 then 1 else 0) (c • d) (c • d) := by
  have hzero : ∀ᵐ q ∂ν, ∀ (x : ι), x ∉ S → ∀ i : Fin n,
      d.val q (fun _ => (x, i)) = 0 := by
    have he : ∀ᵐ z ∂ν.prod Measure.count, z.2 ∉ S →
        ∀ i : Fin n, d.val z.1 (fun _ => (z.2,i)) = 0 := by
      filter_upwards [hd, siteEmbedding_ae d] with z hz he hx i
      rw [← he i, hz hx]
      rfl
    exact (Measure.ae_ae_of_ae_prod he).mono fun q hq => Measure.ae_count_iff.mp hq
  filter_upwards [hzero, Lp.coeFn_smul c d.val] with q hq hsm I
  by_cases hi : ρ ((I 0).1) = 0
  · simp [labels, hi]
  · have hx : (I 0).1 ∉ S := fun h => hi (hS _ h)
    have he : I = fun _ => I 0 := funext fun i => congrArg I (Subsingleton.elim i 0)
    have hz := hq (I 0).1 hx (I 0).2
    rw [← he] at hz
    change ((c • d.val) q) I = _
    rw [show (c • d : T).val = c • d.val from rfl, labels, ite_eq_right hi, hsm]
    simp [hz]

omit [IsFiniteMeasure ν] in
/-- Removing a subset of the retained labels can only reduce the layer norm. -/
theorem mask_le_projection (B R : Set ι) (hBR : B ⊆ R) (d : T) :
    ‖siteMask B (siteEmbedding d)‖ ≤ ‖(retained R).starProjection d‖ := by
  let v := (retained R).starProjection d
  have he : siteMask B (siteEmbedding d) = siteMask B (siteEmbedding v) := by
    apply Lp.ext
    have hp := Measure.quasiMeasurePreserving_fst
      (μ := ν) (ν := (Measure.count : Measure ι)) |>.ae (retained_projection_apply R d)
    filter_upwards [siteMask_ae B (siteEmbedding d), siteMask_ae B (siteEmbedding v),
      siteEmbedding_ae d, siteEmbedding_ae v, hp] with z hz hz' hd hv hp
    by_cases hB : z.2 ∈ B
    · rw [hz, hz', ite_eq_left hB, ite_eq_left hB]
      apply PiLp.ext
      intro i
      rw [hd i, hv i]
      symm
      simpa [v, hBR hB] using hp (fun _ => (z.2,i))
    · simp [hz, hz', hB]
  rw [he]
  exact (siteMask_norm B _).trans_eq (siteEmbedding.norm_map v)

omit [IsFiniteMeasure ν] in
private theorem wave_project_bound (β : ℝ)
    (W : ℝ → V →L[ℂ] V) (hW : IsWaveGroup (gradGraph ν) W)
    (B : Set ι) (f g : FunL2 ν) (s : ℝ) :
    ‖siteMask B (W (s/√β) (pair (f,0))).snd -
      siteMask B (W (s/√β) (pair (g,0))).snd‖ ≤ ‖f-g‖ := by
  rw [← map_sub]
  refine (siteMask_norm B _).trans ?_
  rw [← WithLp.sub_snd, ← map_sub, ← WithLp.toLp_sub]
  simp only [Prod.mk_sub_mk, sub_self]
  exact (WithLp.norm_snd_le (FunL2 ν) _).trans_eq
    (by rw [wave_norm hW]; simp)

/-- Factorial propagation on a finite conditional law, with arbitrary square integrable source. -/
theorem finite_layer (β k : ℝ) (hβ : 0 < β) (hn : 3 ≤ n)
    (C : ι → ι → ℝ) (g : ι → Amb n) (hC : ∀ x y, C x y = C y x ∧ 0 ≤ C x y)
    (hD : ∀ x, ∑ y, C x y ≤ 4)
    (hν : ν = expLaw (fun u => pairPotential β C g u + k))
    (hG : Spectrum.IsClosedGraph (gradGraph ν))
    (W : ℝ → V →L[ℂ] V) (hW : IsWaveGroup (gradGraph ν) W)
    (ρ : ι → ℕ∞) (hρ : ∀ x y, C x y ≠ 0 → ρ x ≤ ρ y + 1)
    (S : Finset ι) (hS : ∀ x ∈ S, ρ x = 0) (B : Set ι) (j : ℕ)
    (hB : ∀ x ∈ B, (j : ℕ∞) ≤ ρ x)
    (f : FunL2 ν) (hf : RangeSupported S f) (s : ℝ) :
    ‖siteMask B (W (s / √β) (pair (f,0))).snd‖ ≤
      4 ^ j * |s| ^ (2*j) / (Nat.factorial (2*j) : ℝ) * ‖f‖ := by
  let K := 4 ^ j * |s| ^ (2*j) / (Nat.factorial (2*j) : ℝ)
  have hK : 0 ≤ K := by positivity
  have hsmooth (f₀ : FunL2 ν) (d₀ : FormL2 ν)
      (hd₀ : pair (f₀,d₀) ∈ gradGraph ν)
      (hzero : ∀ᵐ z ∂ν.prod Measure.count, z.2 ∉ S → d₀ z = 0) :
      ‖siteMask B (W (s/√β) (pair (f₀,0))).snd‖ ≤ K * ‖f₀‖ := by
    obtain ⟨d, rfl, hd⟩ := (gradient_mem_iff _ _).mp hd₀
    let c : ℝ := 1 / √β
    have hc : c ≠ 0 := by positivity
    have hU : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun u => pairPotential β C g u + k) :=
      (Tools.pairPotential_contDiff β C g).add contDiff_const
    obtain ⟨Z, hZ, hZrep, hnorm⟩ := fibre_hodge _ hU hν c hc hG W hW f₀ d hd
    let R : Set ι := {x | (j : ℕ∞) ≤ ρ x}
    let V₀ := (retained R).starProjection (Z s)
    have hIv : IsLabelMul (fun l => if ρ (l 0) = 0 then 1 else 0)
        (Complex.I • (c : ℂ) • d) (Complex.I • (c : ℂ) • d) := by
      rw [smul_smul]
      exact supported_velocity ρ S hS d hzero _
    have hV : IsLabelMul (fun l => if (j : ℕ∞) ≤ ρ (l 0) then 1 else 0) (Z s) V₀ :=
      by
        filter_upwards [retained_label_mul R (Z s)] with q hq I
        by_cases hx : (j : ℕ∞) ≤ ρ ((I 0).1) <;> simpa [R, V₀, labels, hx] using hq I
    have ht := shifted_tail β 1 k C g hn hβ le_rfl hC hD ρ hρ
    rw [← hν] at ht
    have htail := ht 0 _ 0 Z (label_zero ρ) hIv (label_zero ρ) hZ j s V₀ hV
    have hsup : sSup ((fun u => ‖Z u‖) '' Set.uIcc 0 s) ≤ ‖f₀‖ := by
      apply csSup_le (Set.Nonempty.image _ ⟨0, Set.left_mem_uIcc⟩)
      rintro _ ⟨u, _, rfl⟩
      exact hnorm u
    rw [show s / √β = s*c by simp [c, div_eq_mul_inv], ← hZrep s]
    refine (mask_le_projection B R hB (Z s)).trans ?_
    refine htail.trans ?_
    rw [one_pow, mul_one]
    exact mul_le_mul_of_nonneg_left hsup hK
  apply le_of_forall_pos_le_add
  intro ε hε
  have hδ : 0 < ε/(K+1) := div_pos hε (by linarith)
  obtain ⟨f₀,d₀,happrox,hd,_,hzero⟩ := supported_gradient_dense S f hf _ hδ
  let P := fun x : FunL2 ν => siteMask B (W (s/√β) (pair (x,0))).snd
  have hdiff : ‖P f - P f₀‖ ≤ ‖f-f₀‖ :=
    wave_project_bound β W hW B f f₀ s
  have hnorm : ‖f₀‖ ≤ ‖f‖ + ‖f₀-f‖ := by
    calc
      _ = ‖f + (f₀-f)‖ := by congr 1; abel
      _ ≤ _ := norm_add_le _ _
  have hh : ‖P f‖ ≤ K * ‖f‖ + (K+1)*‖f₀-f‖ := by
    calc
      _ = ‖P f₀ + (P f-P f₀)‖ := by congr 1; abel
      _ ≤ ‖P f₀‖ + ‖P f-P f₀‖ := norm_add_le _ _
      _ ≤ K*‖f₀‖ + ‖f₀-f‖ := by
        rw [norm_sub_rev f₀ f]
        exact add_le_add (hsmooth f₀ d₀ hd hzero) hdiff
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hnorm hK]
  exact hh.trans (by nlinarith [(lt_div_iff₀ (show 0 < K+1 by linarith)).mp happrox])

end SigmaModel.WaveLayer

