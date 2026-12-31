module

public import SigmaModel.Statements.Obs.EdgesPrinted
import SigmaModel.Proofs.Obs.Isometry.RootFamily
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The corrected edge kernel `c₀ + 𝖤²` is a lift (L790-L794, L933, L6656-L6658)

`K = ∇* (c₀ + 𝖤²) ∇` with the expansion `K = ω + O(|p|⁴)` of the class gives `𝖡(0) = I`; positivity
and the exponential sums of `𝖡` give the exponential sums of `𝖡⁻¹`.
-/

public section

namespace SigmaModel.ObsEdgesPrinted

open Bg ObsFold ObsEdgeLift ObsIsometry

local infixr:75 " ⬝ " => kerMul
local postfix:max "ᵀ" => kerT

/-- `∇* 𝖡 ∇` in Fourier variables, coefficient by coefficient. -/
private theorem wave_shift {β : EdgeCoef} {a M : ℝ} (ha : 0 < a) (h : β.DistLe 0 a M)
    {p : Momentum} (hp : p ∈ momentumStrip (a / 2)) (i j : Fin 2) (s : Lattice) :
    HasSum (fun z => (β (z + s) i j : ℂ) * latticeWave p z)
      (latticeWave p (-s) * edgeSymbol β p i j) := by
  have hs : HasSum (fun z => (β z i j : ℂ) * latticeWave p z) (edgeSymbol β p i j) :=
    (Summable.of_norm ((waveSymbol_weighted ha (entry_dist h i j)).2.1 p hp)).hasSum
  have h' := ((Equiv.addRight s).hasSum_iff.mpr hs).mul_left (latticeWave p (-s))
  refine h'.congr_fun fun z => ?_
  change (β (z + s) i j : ℂ) * latticeWave p z =
    latticeWave p (-s) * ((β (z + s) i j : ℂ) * latticeWave p (z + s))
  have he : latticeWave p z = latticeWave p (-s) * latticeWave p (z + s) := by
    rw [← wave_add, show -s + (z + s) = z by abel]
  rw [he]
  ring

private theorem wave_form {β : EdgeCoef} {a M : ℝ} (ha : 0 < a) (h : β.DistLe 0 a M)
    {p : Momentum} (hp : p ∈ momentumStrip (a / 2)) :
    ObsEdgeLift.waveSymbol (formOfEdge β) p = compression (edgeSymbol β p) p := by
  have hsum : HasSum (fun z => (formOfEdge β z : ℂ) * latticeWave p z)
      (∑ i, ∑ j, (latticeWave p (-(unitStep i - unitStep j)) * edgeSymbol β p i j -
        latticeWave p (-unitStep i) * edgeSymbol β p i j -
        latticeWave p (-(-unitStep j)) * edgeSymbol β p i j +
        latticeWave p (-0) * edgeSymbol β p i j)) := by
    have h' := hasSum_sum (s := Finset.univ) fun i (_ : i ∈ Finset.univ) =>
      hasSum_sum (s := Finset.univ) fun j (_ : j ∈ Finset.univ) =>
        (((wave_shift ha h hp i j (unitStep i - unitStep j)).sub
          (wave_shift ha h hp i j (unitStep i))).sub
          (wave_shift ha h hp i j (-unitStep j))).add (wave_shift ha h hp i j 0)
    refine h'.congr_fun fun z => ?_
    simp only [formOfEdge, Complex.ofReal_sum, Complex.ofReal_add, Complex.ofReal_sub,
      Finset.sum_mul, add_sub_assoc, sub_eq_add_neg z, add_zero]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  refine hsum.tsum_eq.trans (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_)
  have h1 : latticeWave p (-unitStep i) = phase (-p) i := by
    rw [← wave_neg, wave_step]
    rfl
  have h2 : latticeWave p (unitStep j) = phase p j := wave_step p j
  rw [neg_sub, show unitStep j - unitStep i = unitStep j + -unitStep i from sub_eq_add_neg _ _,
    wave_add, neg_neg, neg_zero, wave_at_zero, h1, h2]
  simp only [backward, forward, show phase p j = Complex.exp (Complex.I * p j) from rfl]
  ring

private theorem laplace_compression (p : Momentum) :
    ObsEdgeLift.waveSymbol laplaceForm p = compression (1 : EdgeMatrix) p := by
  have h (i : Fin 2) : phase (-p) i * phase p i = 1 := by
    simp only [phase, Pi.neg_apply, ← Complex.exp_add, mul_neg, neg_add_cancel, Complex.exp_zero]
  rw [laplace_wave]
  simp only [compression, Fin.sum_univ_two, Matrix.one_apply_eq,
    Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide),
    Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by decide), mul_zero, zero_mul, add_zero, zero_add,
    mul_one, backward, forward]
  have e0 := h 0
  have e1 := h 1
  simp only [phase, Pi.neg_apply] at e0 e1 ⊢
  linear_combination -e0 - e1

/-- `𝖡(0) = I` for a symmetric kernel with exponential sums whose form is in a class. -/
private theorem zero_mode {F : FormClass} {β : EdgeCoef} {a M : ℝ} (ha : 0 < a)
    (h : β.DistLe 0 a M) (hs : ∀ z i j, β (-z) j i = β z i j)
    (hκ : IsForm F (formOfEdge β)) :
    ∀ i j, HasSum (fun z => β z i j) (if i = j then 1 else 0) := by
  have hsum (i j : Fin 2) : Summable fun z => β z i j :=
    Summable.of_norm (by
      simpa only [Real.norm_eq_abs] using weighted_summable ha.le (entry_dist h i j))
  let m (i j : Fin 2) := ∑' z, β z i j
  have hm (i j : Fin 2) : edgeSymbol β 0 i j = (m i j : ℂ) := by
    change (∑' z, (β z i j : ℂ) * latticeWave 0 z) = _
    simp only [wave_zero_momentum, mul_one, m, Complex.ofReal_tsum]
  have hmsymm (i j : Fin 2) : m j i = m i j := by
    refine ((Equiv.neg Lattice).tsum_eq fun z => β z j i).symm.trans (tsum_congr fun z => ?_)
    exact hs z i j
  let g (i j : Fin 2) (p : Momentum) :=
    -phase (-p) i * (edgeSymbol β p i j - (1 : EdgeMatrix) i j)
  let f (p : Momentum) := ObsEdgeLift.waveSymbol (formOfEdge β) p -
    ObsEdgeLift.waveSymbol laplaceForm p
  have hb : 0 < a / 2 := half_pos ha
  have hf : QuarticAtZero f F.upper := by
    intro p hp
    have h1 : ObsEdgeLift.waveSymbol (formOfEdge β) (realMomentum p) =
        (formSymbol (formOfEdge β) p : ℂ) :=
      waveSymbol_real (form_even hκ) (weighted_summable F.rate_pos.le
        (fun S => by simpa using hκ.decay S)) p
    have h2 : ObsEdgeLift.waveSymbol laplaceForm (realMomentum p) = (latticeSymbol p : ℂ) := by
      rw [laplace_wave]
      simp only [latticeSymbol, Fin.sum_univ_two, realMomentum]
      have he (y : ℝ) : Complex.exp (Complex.I * (y : ℂ)) +
          Complex.exp (Complex.I * (-(y : ℂ))) = 2 * Complex.cos y := by
        rw [Complex.cos]
        ring_nf
      push_cast
      linear_combination -(he (p 0)) - he (p 1)
    change ‖ObsEdgeLift.waveSymbol (formOfEdge β) (realMomentum p) -
      ObsEdgeLift.waveSymbol laplaceForm (realMomentum p)‖ ≤ _
    rw [h1, h2, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact hκ.expand p hp
  have hg (i j : Fin 2) : ContinuousOn (g i j) (momentumStrip (a / 2)) := by
    have hp : Continuous fun p : Momentum => -phase (-p) i := by
      unfold phase
      fun_prop
    exact hp.continuousOn.mul
      ((edgeSymbol_strip ha h i j).2.1.continuousOn.sub continuousOn_const)
  have he : ∀ p ∈ momentumStrip (a / 2),
      (∑ i, ∑ j, forward p i * forward p j * g i j p) = f p := by
    intro p hp
    have hback (i : Fin 2) : backward p i = -phase (-p) i * forward p i := by
      have h1 : phase (-p) i * phase p i = 1 := by
        simp only [phase, Pi.neg_apply, ← Complex.exp_add, mul_neg, neg_add_cancel,
          Complex.exp_zero]
      change phase (-p) i - 1 = -phase (-p) i * (phase p i - 1)
      linear_combination h1
    simp only [f, wave_form ha h hp, laplace_compression, compression,
      ← Finset.sum_sub_distrib, hback, g]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hz := secondDivision_zero hb hf hg he
  have hp0 (i : Fin 2) : phase (-0) i = 1 := by simp [phase]
  intro i j
  have h1 := hz i j
  simp only [g, hp0, hm, neg_one_mul] at h1
  have h2 : ((m i j : ℂ) - (1 : EdgeMatrix) i j) + ((m j i : ℂ) - (1 : EdgeMatrix) j i) = 0 := by
    linear_combination -h1
  have h3 : (1 : EdgeMatrix) j i = (1 : EdgeMatrix) i j := by
    simp only [Matrix.one_apply, eq_comm (a := j)]
  rw [hmsymm i j, h3, ← two_mul] at h2
  have h4 : (m i j : ℂ) = (1 : EdgeMatrix) i j :=
    sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left two_ne_zero)
  have h5 : m i j = if i = j then 1 else 0 := by
    rw [Matrix.one_apply] at h4
    split_ifs at h4 ⊢ <;> exact_mod_cast h4
  exact h5 ▸ (hsum i j).hasSum

/-- `c₀ + E²` is at least `c₀` for a symmetric `E` with absolute row and column sums. -/
private theorem square_lower {E : EdgeOf Lattice → EdgeOf Lattice → ℝ} (hE : AbsBound E)
    (hs : ∀ e f, E e f = E f e) (c₀ : ℝ) (S : Finset (EdgeOf Lattice))
    (h : EdgeOf Lattice → ℝ) :
    c₀ * ∑ e ∈ S, h e ^ 2 ≤
      ∑ e ∈ S, ∑ f ∈ S, h e * (c₀ * kerOne e f + kerMul E E e f) * h f := by
  classical
  have hsum (e f : EdgeOf Lattice) : Summable fun g => E e g * E g f :=
    ((hE.mul hE).1 e f).of_norm
  have h1 : (∑ e ∈ S, ∑ f ∈ S, h e * (c₀ * kerOne e f) * h f) = c₀ * ∑ e ∈ S, h e ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e he => ?_
    rw [Finset.sum_eq_single_of_mem e he]
    · simp only [kerOne, ite_true]
      ring
    · intro f _ hf
      simp [kerOne, Ne.symm hf]
  have h2 : 0 ≤ ∑ e ∈ S, ∑ f ∈ S, h e * kerMul E E e f * h f := by
    have he : (∑ e ∈ S, ∑ f ∈ S, h e * kerMul E E e f * h f) =
        ∑' g, (∑ e ∈ S, h e * E e g) ^ 2 := by
      have ht (e f : EdgeOf Lattice) :
          Summable fun g => h e * (E e g * E g f) * h f :=
        ((hsum e f).mul_left (h e)).mul_right (h f)
      have h3 (e f : EdgeOf Lattice) : h e * kerMul E E e f * h f =
          ∑' g, h e * (E e g * E g f) * h f := by
        rw [kerMul, ← tsum_mul_left, ← tsum_mul_right]
      simp only [h3]
      rw [Finset.sum_congr rfl fun e (_ : e ∈ S) =>
        (Summable.tsum_finsetSum fun f (_ : f ∈ S) => ht e f).symm,
        ← Summable.tsum_finsetSum fun e (_ : e ∈ S) => summable_sum fun f _ => ht e f]
      refine tsum_congr fun g => ?_
      rw [pow_two, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun f _ => ?_
      rw [hs g f]
      ring
    rw [he]
    exact tsum_nonneg fun _ => sq_nonneg _
  simp only [mul_add, add_mul, Finset.sum_add_distrib]
  linarith

end SigmaModel.ObsEdgesPrinted

namespace SigmaModel

open Bg ObsFold ObsEdgeLift ObsIsometry ObsEdgesPrinted

local infixr:75 " ⬝ " => kerMul
local postfix:max "ᵀ" => kerT

theorem CorrectedKernel.proof : CorrectedKernel.Stmt := by
  refine ⟨fun F c₀ c B hc₀ hc => ?_, fun c₀ h0 h1 => ?_⟩
  swap
  · have h : edgeKer (edgeScalar √(1 - c₀)) =
        √(1 - c₀) • (kerOne : EdgeOf Lattice → EdgeOf Lattice → ℝ) := edgeKer_scalar _
    rw [edgeKer_scalar, h, kernel_smul_mul, kernel_mul_smul, kerMul_one_left, smul_smul,
      ← pow_two, Real.sq_sqrt (sub_nonneg.mpr h1), ← add_smul, add_sub_cancel]
  let M := 2 * c₀ + 2 * B * B + 1
  have hM : 0 < M := by
    have := mul_self_nonneg B
    dsimp [M]
    linarith
  obtain ⟨c₁, B₁, hc₁, hB₁, hinv⟩ := exists_edge_inverse c M c₀ hc hM hc₀
  let c' := min c (min c₁ c₀)
  refine ⟨c', max M B₁, lt_min hc (lt_min hc₁ hc₀), lt_max_of_lt_left hM,
    fun κ ε hκ hε => ?_⟩
  let β := edgeScalar c₀ + coefMul ε ε
  have hE := kernel_abs hc.le hε.bound
  have hker : edgeKer β = c₀ • (kerOne : EdgeOf Lattice → EdgeOf Lattice → ℝ) +
      kerMul (edgeKer ε) (edgeKer ε) := by
    change edgeKer (edgeScalar c₀) + edgeKer (coefMul ε ε) = _
    rw [edgeKer_scalar, edgeKer_mul]
  have hb : β.DistLe 0 c M := by
    have h := dist_add (dist_mono (scalar_bound c₀ c) le_rfl le_rfl)
      (coefMul_bound hc.le hε.bound hε.bound)
    rw [add_zero, abs_of_pos hc₀] at h
    exact dist_mono h le_rfl (by dsimp [M]; linarith)
  have hsymm : ∀ z i j, β (-z) j i = β z i j := by
    rw [coef_symm_iff, hker]
    have ht : (kerT (edgeKer ε)) = edgeKer ε := (coef_symm_iff ε).mp hε.symm
    have h1 : (kerT (kerOne : EdgeOf Lattice → EdgeOf Lattice → ℝ)) = kerOne := by
      funext x y
      exact congrFun (congrFun transpose_one x) y
    change c₀ • kerT kerOne + kerT (kerMul (edgeKer ε) (edgeKer ε)) = _
    rw [h1, transpose_mul, ht]
  have hform : formOfEdge β = κ := by
    have hq : coefMul ε ε = β - edgeScalar c₀ := (add_sub_cancel_left _ _).symm
    have hgram := tall_gram_of_square hc.le hc₀.le hε.bound hε.symm hq
    have hA := tall_abs c₀ hE
    have hD := ObsTorus.grad_abs
    have hrows (i : Fin 2) :
        AbsBound (fun e y => rowKer unitStep c₀ (edgeKer ε) (i, e) y) := by
      by_cases hi : i = 0
      · simp only [rowKer, hi, ite_true]
        exact abs_smul hD (√c₀)
      · simpa only [rowKer, hi, ite_false] using (hE.mul hD).2
    have he : ((tall c₀ (edgeKer ε)) ⬝ gradKer unitStep)ᵀ ⬝
        ((tall c₀ (edgeKer ε)) ⬝ gradKer unitStep) = convKer (formOfEdge β) := by
      rw [gram_product hA hD]
      rw [hgram, edge_form_identity (kernel_abs hc.le hb)]
    rw [← row_tall, gram_finite_rows hrows, Fin.sum_univ_two] at he
    change (√c₀ • gradKer unitStep)ᵀ ⬝ (√c₀ • gradKer unitStep) +
      (edgeKer ε ⬝ gradKer unitStep)ᵀ ⬝ (edgeKer ε ⬝ gradKer unitStep) = _ at he
    have ht : (kerT (√c₀ • gradKer unitStep)) = √c₀ • kerT (gradKer unitStep) := rfl
    rw [ht, kernel_smul_mul, kernel_mul_smul, smul_smul, ← pow_two, Real.sq_sqrt hc₀.le] at he
    funext z
    have h0 := hε.form 0 z
    have h1 := congrFun (congrFun he 0) z
    change c₀ * _ + _ = _ at h1
    have h2 := h1.symm.trans h0
    simpa only [convKer, sub_zero] using h2
  have hbc : β.DistLe 0 c' (max M B₁) := dist_mono hb (min_le_left _ _) (le_max_left _ _)
  have hlow : EdgeLower β c₀ := by
    intro S h
    rw [hker]
    exact square_lower hE (fun e f => by
      have ht := congrFun (congrFun ((coef_symm_iff ε).mp hε.symm) f) e
      exact ht) c₀ S h
  obtain ⟨J, hJ, hJi⟩ := hinv β hb hlow
  refine ⟨β, hker, ⟨hsymm, hform, zero_mode hc hb hsymm (hform ▸ hκ), ?_, hbc,
    ⟨J, dist_mono hJ ((min_le_right _ _).trans (min_le_left _ _)) (le_max_right _ _), hJi⟩, ?_⟩⟩
  · intro S h
    exact (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _))
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans (hlow S h)
  · rw [← fixed_iff_turn]
    have ha : rotate (edgeScalar c₀) = edgeScalar c₀ := (fixed_iff_turn _).mpr (scalar_turn c₀)
    have he : rotate ε = ε := (fixed_iff_turn _).mpr hε.turn
    have hadd (U V : EdgeCoef) : rotate (U + V) = rotate U + rotate V := by
      funext z i j
      simp only [rotate, Pi.add_apply]
      ring
    change rotate (edgeScalar c₀ + coefMul ε ε) = edgeScalar c₀ + coefMul ε ε
    rw [hadd, rotate_product, ha, he]

end SigmaModel
