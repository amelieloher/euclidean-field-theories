module

public import SigmaModel.Proofs.Obs.FreeStep.Symbol
public import Mathlib.Algebra.Order.ToIntervalMod
public import Mathlib.Analysis.Real.Pi.Bounds

/-! Periodic continuation from the overlap of two momentum cubes (L847, L6697). -/

public section

namespace SigmaModel.FreeStep

/-- Coordinatewise momentum shift by a lattice period. -/
@[expose] noncomputable def periodShift (n : Lattice) : Fin 2 → ℂ :=
  fun i => (2 * Real.pi : ℝ) * (n i : ℂ)

/-- An open complex neighborhood of the real momentum cube. -/
@[expose] def momentumBox (r b : ℝ) : Set (Fin 2 → ℂ) :=
  {p | (∀ i, |(p i).re| < r) ∧ p ∈ Bg.momentumStrip b}

theorem isOpen_box (r b : ℝ) : IsOpen (momentumBox r b) := by
  rw [show momentumBox r b = (⋂ i, {p : Fin 2 → ℂ | |(p i).re| < r}) ∩
    ⋂ i, {p : Fin 2 → ℂ | |(p i).im| < b} by ext p; simp [momentumBox, Bg.momentumStrip]]
  exact (isOpen_iInter_of_finite fun _ => isOpen_lt (by fun_prop) continuous_const).inter
    (isOpen_iInter_of_finite fun _ => isOpen_lt (by fun_prop) continuous_const)

theorem isOpen_strip (b : ℝ) : IsOpen (Bg.momentumStrip b) := by
  rw [show Bg.momentumStrip b = ⋂ i, {p : Fin 2 → ℂ | |(p i).im| < b} by
    ext p; simp [Bg.momentumStrip]]
  exact isOpen_iInter_of_finite fun _ => isOpen_lt (by fun_prop) continuous_const

theorem periodShift_add (m n : Lattice) : periodShift (m + n) = periodShift m + periodShift n := by
  funext i
  simp [periodShift, mul_add]

theorem periodShift_neg (n : Lattice) : periodShift (-n) = -periodShift n := by
  funext i
  simp [periodShift]

theorem periodShift_im (n : Lattice) (i : Fin 2) : (periodShift n i).im = 0 := by
  simp [periodShift]

theorem wave_shift (p : Fin 2 → ℂ) (n x : Lattice) :
    Bg.latticeWave (p + periodShift n) x = Bg.latticeWave p x := by
  have h : Complex.I * (∑ i, (p + periodShift n) i * (x i : ℂ)) =
      Complex.I * (∑ i, p i * (x i : ℂ)) + (∑ i, n i * x i : ℤ) * (2 * Real.pi * Complex.I) := by
    simp only [Fin.sum_univ_two, periodShift, Pi.add_apply, Int.cast_add, Int.cast_mul,
      Complex.ofReal_mul, Complex.ofReal_ofNat]
    ring
  rw [Bg.latticeWave, h, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rfl

theorem waveSymbol_shift (κ : Lattice → ℝ) (p : Fin 2 → ℂ) (n : Lattice) :
    waveSymbol κ (p + periodShift n) = waveSymbol κ p := by
  simp only [waveSymbol, wave_shift]

theorem shift_to_cube (p : Fin 2 → ℂ) :
    ∃ (q : Fin 2 → ℂ) (n : Lattice), (∀ i, |(q i).re| ≤ Real.pi) ∧ p = q + periodShift n := by
  let n : Lattice := fun i => toIocDiv Real.two_pi_pos (-Real.pi) (p i).re
  let q := p - periodShift n
  refine ⟨q, n, ?_, (sub_add_cancel p (periodShift n)).symm⟩
  intro i
  have he : (q i).re = toIocMod Real.two_pi_pos (-Real.pi) (p i).re := by
    have h := toIocMod_add_toIocDiv_zsmul Real.two_pi_pos (-Real.pi) (p i).re
    dsimp [q, periodShift, n]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.intCast_re,
      Complex.ofReal_im, Complex.intCast_im, mul_zero, sub_zero]
    rw [zsmul_eq_mul] at h
    linarith only [h]
  rw [he]
  have h := toIocMod_mem_Ioc Real.two_pi_pos (-Real.pi) (p i).re
  exact abs_le.mpr ⟨h.1.le, by linarith only [h.2]⟩

private theorem reduce_box {p : Fin 2 → ℂ} {r b : ℝ} (hr : Real.pi < r)
    (hp : p ∈ Bg.momentumStrip b) :
    ∃ n : Lattice, p - periodShift n ∈ momentumBox r b := by
  obtain ⟨q, n, hq, rfl⟩ := shift_to_cube p
  refine ⟨n, ?_⟩
  rw [add_sub_cancel_right]
  exact ⟨fun i => (hq i).trans_lt hr, fun i => by
    simpa only [Pi.add_apply, Complex.add_im, periodShift_im, add_zero] using hp i⟩

theorem strip_of_box {r b B : ℝ} {f : (Fin 2 → ℂ) → ℂ} (hr : Real.pi < r)
    (hf : DifferentiableOn ℂ f (momentumBox r b)) (hb : ∀ p ∈ momentumBox r b, ‖f p‖ ≤ B)
    (hper : ∀ p n, p ∈ momentumBox r b → p + periodShift n ∈ momentumBox r b →
      f (p + periodShift n) = f p) :
    ∃ f' : (Fin 2 → ℂ) → ℂ, Bg.StripSymbol b B f' ∧ Set.EqOn f' f (momentumBox r b) := by
  classical
  let f' p := if hp : p ∈ Bg.momentumStrip b then
      f (p - periodShift (Classical.choose (reduce_box hr hp))) else 0
  have hlocal (p : Fin 2 → ℂ) (n : Lattice) (hn : p - periodShift n ∈ momentumBox r b) :
      f' p = f (p - periodShift n) := by
    have hpi : p ∈ Bg.momentumStrip b := fun i => by
      simpa only [Pi.sub_apply, Complex.sub_im, periodShift_im, sub_zero] using hn.2 i
    simp only [f', dite_eq_left hpi]
    have he : p - periodShift n + periodShift (n - Classical.choose (reduce_box hr hpi)) =
        p - periodShift (Classical.choose (reduce_box hr hpi)) := by
      simp only [sub_eq_add_neg, periodShift_add, periodShift_neg]
      abel
    rw [← he]
    exact hper _ _ hn (he.symm ▸ Classical.choose_spec (reduce_box hr hpi))
  refine ⟨f', ⟨?_, ?_, ?_⟩, ?_⟩
  · intro i p
    let n : Lattice := Pi.single i 1
    have he : Function.update p i (p i + (2 * Real.pi : ℝ)) = p + periodShift n := by
      funext j
      by_cases h : j = i
      · subst j
        simp [periodShift, n]
      · simp [Function.update_of_ne h, periodShift, n, Pi.single_eq_of_ne h]
    rw [he]
    by_cases hp : p ∈ Bg.momentumStrip b
    · obtain ⟨m, hm⟩ := reduce_box hr hp
      have he' : p + periodShift n - periodShift (m + n) = p - periodShift m := by
        rw [periodShift_add]
        abel
      rw [hlocal _ _ (he'.symm ▸ hm), hlocal _ _ hm, he']
    · have hh : p + periodShift n ∉ Bg.momentumStrip b := fun h => hp (fun j => by
        simpa only [Pi.add_apply, Complex.add_im, periodShift_im, add_zero] using h j)
      simp [f', hp, hh]
  · intro p hp
    obtain ⟨n, hn⟩ := reduce_box hr hp
    have ht : Continuous (fun z : Fin 2 → ℂ => z - periodShift n) := by fun_prop
    have hmem : ∀ᶠ z in nhds p, z - periodShift n ∈ momentumBox r b :=
      ht.continuousAt.eventually_mem ((isOpen_box r b).mem_nhds hn)
    have hDiff : DifferentiableAt ℂ f (p - periodShift n) :=
      hf.differentiableAt ((isOpen_box r b).mem_nhds hn)
    have hg : DifferentiableAt ℂ (fun z : Fin 2 → ℂ => z - periodShift n) p := by fun_prop
    have hfg : DifferentiableAt ℂ (fun z => f (z - periodShift n)) p := hDiff.comp p hg
    exact (hfg.congr_of_eventuallyEq (hmem.mono fun z hz => hlocal z n hz)).differentiableWithinAt
  · intro p hp
    obtain ⟨n, hn⟩ := reduce_box hr hp
    rw [hlocal _ _ hn]
    exact hb _ hn
  · intro p hp
    have hzero : periodShift 0 = 0 := by funext i; simp [periodShift]
    have hn : p - periodShift 0 ∈ momentumBox r b := by simpa only [hzero, sub_zero] using hp
    rw [hlocal _ _ hn, hzero, sub_zero]

end SigmaModel.FreeStep

