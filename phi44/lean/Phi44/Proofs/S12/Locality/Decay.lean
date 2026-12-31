module

public import Phi44.Statements.S12.SecondDerivativeLocality
public import Phi44.Statements.S12.Integration
public import Phi44.Statements.Foundations.S8b.FlowDomain
import Phi44.Proofs.S12.Locality.Iteration
import Phi44.Proofs.S12.Locality.Localization
import Phi44.Proofs.S12.Locality.Norms
import Phi44.Proofs.S12.Locality.Partition
import Phi44.Proofs.S12.Locality.Response
import Phi44.Proofs.S12.Locality.ResponseDomain
import Phi44.Proofs.S12.Locality.TensorEnergy
import Phi44.Proofs.S12.Locality.Weak
import Phi44.Proofs.S12.OneForm.Quartic
import Phi44.Proofs.S7.Coercive.Geometry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exponential locality of the response Hessian

The cutoff in the distance between tensor indices is the one at
paper line 4193. Its localization error is confined to the enlarged
tail at line 4197. A real cutoff width proportional to the response
length suffices for the contraction, since the distances are real.
-/

open Filter MeasureTheory Finset
open scoped ENNReal ContDiff

namespace Phi44.Proofs

variable {L : ℕ} [NeZero L]

private abbrev SitePair (L : ℕ) := TorusSite L × TorusSite L

private noncomputable def pairDist (a : SitePair L) : ℝ := torusDist a.1 a.2

private theorem bond_dist_increment (a b : SitePair L) (hb : localityTensorBonds a b ≠ 0) :
    |pairDist a - pairDist b| ≤ 1 := by
  obtain ⟨h, hd⟩ | ⟨h, hd⟩ := locality_tensor_bond_cases a b hb
  · have hh := coercive_dist_increment a.1 b.1 b.2
    simpa only [pairDist, h] using hh.trans hd
  · have hh := coercive_dist_increment a.2 b.2 b.1
    have hh' := hh.trans hd
    rw [coercive_dist_comm a.2 b.1, coercive_dist_comm b.2 b.1] at hh'
    simpa only [pairDist, h] using hh'

private noncomputable def bandCut (d r : ℝ) (a : SitePair L) : ℝ :=
  min 1 (max 0 ((pairDist a - d) / r))

omit [NeZero L] in
private theorem bandCut_range (d r : ℝ) (a : SitePair L) :
    0 ≤ bandCut d r a ∧ bandCut d r a ≤ 1 :=
  ⟨le_min zero_le_one (le_max_left ..), min_le_left ..⟩

omit [NeZero L] in
private theorem bandCut_ne_zero {d r : ℝ} (hr : 0 < r) (a : SitePair L) :
    bandCut d r a ≠ 0 ↔ d < pairDist a := by
  have hp : 0 < bandCut d r a ↔ d < pairDist a := by
    simp only [bandCut, lt_min_iff, zero_lt_one, true_and, lt_max_iff, lt_irrefl,
      false_or, div_pos_iff_of_pos_right hr, sub_pos]
  exact ⟨fun h => hp.mp (lt_of_le_of_ne (bandCut_range d r a).1 h.symm),
    fun h => (hp.mpr h).ne'⟩

omit [NeZero L] in
private theorem bandCut_eq_one {d r : ℝ} (hr : 0 < r) {a : SitePair L} (ha : d + r ≤ pairDist a) :
    bandCut d r a = 1 :=
  min_eq_left ((one_le_div hr).mpr (by linarith only [ha]) |>.trans (le_max_right ..))

private theorem bandCut_lip {d r : ℝ} (hr : 0 < r) {a b : SitePair L}
    (hb : localityTensorBonds a b ≠ 0) : |bandCut d r a - bandCut d r b| ≤ 1 / r := by
  let t (a : SitePair L) := (pairDist a - d) / r
  have hh : |t a - t b| ≤ 1 / r := by
    rw [show t a - t b = (pairDist a - pairDist b) / r by dsimp [t]; ring,
      abs_div, abs_of_pos hr]
    exact div_le_div_of_nonneg_right (bond_dist_increment a b hb) hr.le
  change |min 1 (max 0 (t a)) - min 1 (max 0 (t b))| ≤ _
  refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
  rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)]
  exact (by simpa only [max_comm (t a) 0, max_comm (t b) 0] using abs_max_sub_max_le_abs (t a) (t b) 0 :
    |max 0 (t a) - max 0 (t b)| ≤ |t a - t b|).trans hh

private noncomputable def partitionCost : ℝ := (2 * (8 : ℝ) ^ 4) * (8 * (1 + 8 * (8 : ℝ) ^ 4)) ^ 2

private theorem partitionCost_nonneg : 0 ≤ partitionCost := by unfold partitionCost; positivity

private theorem band_variation {d r : ℝ} (hr : 0 < r) (hdr : r ≤ d)
    (S : Finset (TorusSite L)) (p : TorusSite L → TorusSite L → ℝ)
    (hp : ∀ x, ∑ i ∈ S, p i x ^ 2 = 1)
    (hvar : ∀ x y, (∑ i ∈ S, (p i x - p i y) ^ 2) ≤ partitionCost * (torusDist x y / d) ^ 2)
    (a b : SitePair L) (hbond : localityTensorBonds a b ≠ 0) :
    (∑ i ∈ S, (p i a.1 * bandCut d r a - p i b.1 * bandCut d r b) ^ 2) / 2 ≤
      (partitionCost + 1) / r ^ 2 := by
  have hd := hr.trans_le hdr
  have hDist : torusDist a.1 b.1 ≤ 1 := by
    rcases locality_tensor_bond_cases a b hbond with ⟨_, hh⟩ | ⟨hh, _⟩
    · exact hh
    · rw [hh, coercive_dist_self]
      exact zero_le_one
  have he (i : TorusSite L) :
      (p i a.1 * bandCut d r a - p i b.1 * bandCut d r b) ^ 2 ≤
        2 * (p i a.1 - p i b.1) ^ 2 +
          2 * (p i b.1 ^ 2 * (bandCut d r a - bandCut d r b) ^ 2) := by
    let x := p i a.1 - p i b.1
    let y := p i b.1 * (bandCut d r a - bandCut d r b)
    have h₀ : p i a.1 * bandCut d r a - p i b.1 * bandCut d r b =
        x * bandCut d r a + y := by dsimp [x, y]; ring
    rw [h₀]
    have he₁ : (x * bandCut d r a + y) ^ 2 ≤ 2 * (x * bandCut d r a) ^ 2 + 2 * y ^ 2 := by
      nlinarith only [sq_nonneg (x * bandCut d r a - y)]
    have he₂ : (x * bandCut d r a) ^ 2 ≤ x ^ 2 := by
      rw [mul_pow]
      exact mul_le_of_le_one_right (sq_nonneg _)
        (by simpa only [one_pow] using pow_le_pow_left₀ (bandCut_range d r a).1 (bandCut_range d r a).2 2)
    dsimp [y] at he₁
    rw [mul_pow (p i b.1)] at he₁
    exact he₁.trans (add_le_add_left (mul_le_mul_of_nonneg_left he₂ (by norm_num : (0 : ℝ) ≤ 2)) _)
  have hh := sum_le_sum (s := S) (fun i _ => he i)
  simp_rw [sum_add_distrib, ← mul_sum, ← sum_mul, hp, one_mul] at hh
  have hr₁ : torusDist a.1 b.1 / d ≤ 1 / r :=
    (div_le_div_of_nonneg_right hDist hd.le).trans (one_div_le_one_div_of_le hr hdr)
  have hr₂ := pow_le_pow_left₀ (div_nonneg (coercive_dist_nonneg ..) hd.le) hr₁ 2
  have hr₃ := pow_le_pow_left₀ (abs_nonneg _) (bandCut_lip hr hbond (d := d)) 2
  rw [sq_abs] at hr₃
  have hh' := (hvar a.1 b.1).trans (mul_le_mul_of_nonneg_left hr₂ partitionCost_nonneg)
  simp only [div_pow, one_pow] at hh' hr₃
  have hid : (partitionCost + 1) / r ^ 2 = partitionCost * (1 / r ^ 2) + 1 / r ^ 2 := by ring
  rw [hid]
  linarith only [hh, hh', hr₃]

private theorem band_error_support {d r : ℝ} (hr : 0 < r)
    (S : Finset (TorusSite L)) (p : TorusSite L → TorusSite L → ℝ)
    (a b : SitePair L) (hbond : localityTensorBonds a b ≠ 0)
    (hne : (∑ i ∈ S, (p i a.1 * bandCut d r a - p i b.1 * bandCut d r b) ^ 2) ≠ 0) :
    d - 1 < pairDist a ∧ d - 1 < pairDist b := by
  have hu : d < pairDist a ∨ d < pairDist b := by
    by_contra! h
    have h1 : bandCut d r a = 0 := not_not.mp fun ha => h.1.not_gt ((bandCut_ne_zero hr a).mp ha)
    have h2 : bandCut d r b = 0 := not_not.mp fun hb => h.2.not_gt ((bandCut_ne_zero hr b).mp hb)
    simp [h1, h2] at hne
  have hδ := bond_dist_increment a b hbond
  rw [abs_sub_le_iff] at hδ
  rcases hu with hu | hu <;> constructor <;> linarith only [hu, hδ.1, hδ.2]

private theorem locality_decay_cutoff (hOne : OneFormIdentity.Stmt) (hFlow : FlowDomain.Stmt)
    (mass g : ℝ) (hg : 0 < g) (U : TorusField L → TorusSite L → TorusSite L → ℂ)
    (hs : ∀ i j, ContDiff ℝ ∞ (fun φ => U φ i j))
    (hU : ∀ i j, IsWeakGrad (torusGibbs L mass g) (fun φ => U φ i j)
      (classicalGrad (fun φ => U φ i j))) {s d r : ℝ} (hs₀ : 0 < s) (hr : 0 < r) (hdr : r ≤ d)
    (hEq : ∀ j u, j ≠ u → ∀ φ, localityGenerator (gibbsEnergy L mass g) (fun ψ => U ψ j u) φ =
        (s : ℂ) * U φ j u +
        (∑ i, (gibbsHessian L mass g φ i j : ℂ) * U φ i u) +
        (∑ i, (gibbsHessian L mass g φ i u : ℂ) * U φ j i)) :
    farNormSq (torusGibbs L mass g) U (d + r) ≤
      ENNReal.ofReal (16 * ((partitionCost + 1) / r ^ 2) / s) * farNormSq (torusGibbs L mass g) U (d - 1) := by
  classical
  let μ := torusGibbs L mass g
  let D := localityTensorGradient μ U
  let N := localityTensorMass μ U
  let P := localityTensorPair μ U
  let M := localityTensorPotential mass g U
  let ρ := bandCut (L := L) d r
  let F : Finset (SitePair L) := univ.filter fun a => d - 1 < pairDist a
  let K := (partitionCost + 1) / r ^ 2
  have hK : 0 ≤ K := div_nonneg (add_nonneg partitionCost_nonneg zero_le_one) (sq_nonneg _)
  have hd := hr.trans_le hdr
  obtain ⟨S, p, _, hp, hdiam, _, _, hvar⟩ := locality_partition L hd
  let χ (i : TorusSite L) (a : SitePair L) := p i a.1 * ρ a
  have hχ (a : SitePair L) : ∑ i ∈ S, χ i a ^ 2 = ρ a ^ 2 := by
    simp only [χ, mul_pow, ← sum_mul, hp, one_mul]
  have hN (a : SitePair L) : 0 ≤ N a := integral_nonneg fun _ => sq_nonneg _
  have hE (a : SitePair L) (hρ : ρ a ≠ 0) : D a + ∑ b, M a b = -s * N a := by
    have hh := (bandCut_ne_zero hr a).mp hρ
    have hne : a.1 ≠ a.2 := by
      intro he
      simp only [pairDist, he, coercive_dist_self] at hh
      exact hh.not_ge hd.le
    exact locality_tensor_energy_equation hOne mass g hg (locality_density hFlow mass g hg) s U hU hs
      a (hEq a.1 a.2 hne)
  have hPos (i : TorusSite L) (_ : i ∈ S) :
      0 ≤ (∑ a, χ i a ^ 2 * D a) +
        ∑ a, ∑ b, χ i a * χ i b * M a b := by
    let S₁ := (univ : Finset (TorusSite L)).filter fun x => p i x ≠ 0
    let S₂ := (univ : Finset (TorusSite L)).filter fun y => ∃ x ∈ S₁, χ i (x, y) ≠ 0
    have hdis : Disjoint S₁ S₂ := by
      rw [disjoint_left]
      intro y hy₁ hy₂
      obtain ⟨x, hx, hxy⟩ := (mem_filter.mp hy₂).2
      have hxy' : ρ (x, y) ≠ 0 := fun h => hxy (by simp [χ, h])
      have hfar := (bandCut_ne_zero hr (x, y)).mp hxy'
      have hclose := hdiam i x y (mem_filter.mp hx).2 (mem_filter.mp hy₁).2
      change d < torusDist x y at hfar
      linarith only [hclose, hfar, hd]
    have hS₁ (x : TorusSite L) (hx : x ∉ S₁) (y : TorusSite L) : χ i (x, y) = 0 := by
      have hzero : p i x = 0 := not_not.mp fun h => hx (mem_filter.mpr ⟨mem_univ _, h⟩)
      simp [χ, hzero]
    have hS₂ (y : TorusSite L) (hy : y ∉ S₂) (x : TorusSite L) : χ i (x, y) = 0 := by
      by_cases hx : x ∈ S₁
      · exact not_not.mp fun h => hy (mem_filter.mpr ⟨mem_univ _, ⟨x, hx, h⟩⟩)
      · exact hS₁ x hx y
    exact locality_tensor_form_nonneg hOne mass g hg U hU S₁ S₂ hdis (χ i) hS₁ hS₂
  have hbound := locality_ims_bound S M localityTensorBonds P D N ρ χ F hK
    (locality_tensor_potential_symm mass g U) locality_tensor_bonds_nonneg locality_tensor_bonds_symm
    (fun a => (locality_tensor_bonds_sum a).le) hN
    (locality_tensor_pair_le U fun i j => (hU i j).1) (locality_tensor_potential_off mass g U)
    hχ hE hPos (band_variation hr hdr S p hp hvar)
    (fun a b hb hne => (band_error_support hr S p a b hb hne).imp
      (fun hh => mem_filter.mpr ⟨mem_univ _, hh⟩) (fun hh => mem_filter.mpr ⟨mem_univ _, hh⟩))
  have hTail₁ : (∑ a, if d + r < pairDist a then N a else 0) ≤ ∑ a, ρ a ^ 2 * N a := by
    apply sum_le_sum
    intro a _
    split_ifs with ha
    · rw [show ρ a = 1 from bandCut_eq_one hr ha.le, one_pow, one_mul]
    · exact mul_nonneg (sq_nonneg _) (hN a)
  have hTail₂ : (∑ a ∈ F, N a) = ∑ a, if d - 1 < pairDist a then N a else 0 := sum_filter ..
  rw [hTail₂] at hbound
  have hreal : (∑ a, if d + r < pairDist a then N a else 0) ≤
      (16 * K * (∑ a, if d - 1 < pairDist a then N a else 0)) / s := by
    apply (le_div_iff₀ hs₀).mpr
    rw [mul_comm _ s]
    exact (mul_le_mul_of_nonneg_left hTail₁ hs₀.le).trans hbound
  have hreal' : (∑ a, if d + r < pairDist a then N a else 0) ≤
      (16 * K / s) * ∑ a, if d - 1 < pairDist a then N a else 0 := by
    simpa only [mul_div_right_comm] using hreal
  have hUL (i j : TorusSite L) := (hU i j).1
  rw [locality_far_sq U hUL, locality_far_sq U hUL,
    ← ENNReal.ofReal_mul (div_nonneg (mul_nonneg (by norm_num) hK) hs₀.le)]
  apply ENNReal.ofReal_le_ofReal
  simpa only [Fintype.sum_prod_type, pairDist, N, localityTensorMass, K] using hreal'

/-- A fixed exponential rate is available at every response length (R ge 1). -/
public theorem locality_decay (hOne : OneFormIdentity.Stmt) (hFlow : FlowDomain.Stmt) :
    ∃ c > (0 : ℝ), ∀ (L : ℕ) [NeZero L] (mass g : ℝ), 0 < g →
      ∀ (k : TorusSite L) (A : ℝ → ℝ) (Z : ℝ → TorusField L → ℂ)
        (G : ℝ → TorusField L → TorusSite L → ℂ),
        IsResponseFamily (torusGibbs L mass g) (wave k) (waveCoeff k) A Z G →
        ∀ R : ℝ, 1 ≤ R →
          (∃ U : TorusField L → TorusSite L → TorusSite L → ℂ,
            ∀ x, IsWeakGrad (torusGibbs L mass g) (fun φ => G R φ x) (fun φ y => U φ x y)) ∧
          ∀ U : TorusField L → TorusSite L → TorusSite L → ℂ,
            (∀ x, IsWeakGrad (torusGibbs L mass g) (fun φ => G R φ x) (fun φ y => U φ x y)) →
            ∀ d d' : ℝ, 0 ≤ d → 0 ≤ d' →
              farNormSq (torusGibbs L mass g) U (d + d') ≤
                ENNReal.ofReal ((4 * Real.exp (-c * d' / R)) ^ 2) *
                  farNormSq (torusGibbs L mass g) U d := by
  let K := partitionCost + 1
  have hK : 1 ≤ K := le_add_of_nonneg_left partitionCost_nonneg
  have hK₀ := zero_lt_one.trans_le hK
  let B := 8 * K + 1
  have hB : 0 < B := by positivity
  refine ⟨Real.log 4 / (2 * B), div_pos (Real.log_pos (by norm_num)) (by positivity), ?_⟩
  intro L _ mass g hg k A Z G hFam R hR
  let μ := torusGibbs L mass g
  have hR₀ := zero_lt_one.trans_le hR
  obtain ⟨U, hU, hSmooth, hForm, hEq⟩ :=
    locality_response_form_domain hFlow mass g hg k (hFam R hR₀)
  refine ⟨⟨U, hU⟩, ?_⟩
  intro V hV d d' hd hd'
  have hdens := locality_density (L := L) hFlow mass g hg
  have hH := OneForm.smoothGibbsEnergy (L := L) mass g
  have hUV (i j : TorusSite L) : (fun φ => U φ i j) =ᵐ[μ] fun φ => V φ i j :=
    locality_weakGrad_unique hH.continuous hdens (hU i) (hV i) j
  have hfar (t : ℝ) : farNormSq μ U t = farNormSq μ V t := by
    unfold farNormSq
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    split_ifs
    · exact lintegral_congr_ae ((hUV i j).mono fun _ hφ => congrArg (fun z : ℂ => ‖z‖ₑ ^ 2) hφ)
    · rfl
  let r := 8 * K * R
  let H := r + 1
  let s := (R ^ 2)⁻¹
  have hr : 0 < r := by positivity
  have hH₀ : 0 < H := by positivity
  have hs : 0 < s := by positivity
  have hHR : H ≤ B * R := by
    dsimp [H, r, B]
    linarith only [hR]
  have hcoef : 16 * (K / r ^ 2) / s ≤ 1 / 4 := by
    have hh : 16 * (K / r ^ 2) / s = (1 / K) / 4 := by
      dsimp [s, r]
      field_simp [hK₀.ne', hR₀.ne']
      ring
    rw [hh]
    exact div_le_div_of_nonneg_right ((div_le_one hK₀).mpr hK) (by norm_num)
  have hstep (t : ℝ) (ht : H ≤ t) :
      farNormSq μ U (t + H) ≤ ENNReal.ofReal (1 / 4) * farNormSq μ U t := by
    have htr : r ≤ t + 1 := by dsimp [H] at ht; linarith only [ht]
    have hc := locality_decay_cutoff hOne hFlow mass g hg U hSmooth hForm hs hr htr hEq
    have h₁ : t + 1 + r = t + H := by dsimp [H]; ring
    have h₂ : t + 1 - 1 = t := by ring
    rw [h₁, h₂] at hc
    exact hc.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal hcoef) _)
  rw [← hfar d, ← hfar (d + d')]
  exact locality_tail_iteration (farNormSq μ U) (locality_far_antitone U) hB hR₀ hH₀ hHR hstep hd hd'

end Phi44.Proofs
