module

public import SigmaModel.Statements.Cal.Smoothing
import SigmaModel.Proofs.Cal.ConstantSupport
import SigmaModel.Proofs.Bg.Sphere.Harmonics.Defs
import SigmaModel.Proofs.Bg.Sphere.Harmonics.Existence
import SigmaModel.Proofs.Spin.Contraction.HarmonicReadout

/-!
# Patches, constant fields and the remainder, P2:L4915–4938

For `CalCancelAnalytic`: the good patches shrink with the radius, constant fields are good and
supported, the harmonic at a unit spin has norm one, and the remainder of a regular family
satisfies the hypotheses of `CalCancelRemainder`.
-/

public section

namespace SigmaModel.CalCancelAnalytic

open SigmaModel.Compact SigmaModel.Stiff SigmaModel.Cal

theorem self_mem_patch {R : ℕ} (x : Site R R) (m : ℕ) : x ∈ Compact.ball x m := by
  refine Finset.mem_image.mpr ⟨(m, m), ?_, ?_⟩
  · simp only [Finset.mem_product, Finset.mem_range]
    omega
  · ext <;> simp

private theorem patch_mono {R : ℕ} (x : Site R R) {r s : ℕ} (h : r ≤ s) :
    Compact.ball x r ⊆ Compact.ball x s := by
  intro y hy
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hy
  simp only [Finset.mem_product, Finset.mem_range] at hk
  refine Finset.mem_image.mpr ⟨(k.1+(s-r), k.2+(s-r)), ?_, ?_⟩
  · simp only [Finset.mem_product, Finset.mem_range]
    omega
  · ext <;> simp [Nat.cast_sub h] <;> ring

variable {s : Schedule} {hs : s.Valid}

theorem cancelGood_mono {i : Fin (s.J+1)} {x : s.LevelSite true i} {m m' : ℕ} {ε : ℝ}
    {V : Level s true i} (h : m ≤ m') (hV : cancelGood i x m' ε V) : cancelGood i x m ε V :=
  fun e h1 h2 => hV e (patch_mono x h h1) (patch_mono x h h2)

theorem cancelGood_const (i : Fin (s.J+1)) (x : s.LevelSite true i) (m : ℕ) {ε : ℝ}
    (hε : 0 ≤ ε) (e : Sph s.n) : cancelGood i x m ε (fun _ => e) := by
  intro b _ _
  simp [chord, hε]

/-- Constant fields are in the closed support. P2:L4891. -/
theorem const_mem_support (D : Chain s hs) (r : Rules) (hr : r.Valid) (hD : r.ChainInput D)
    (i : Fin (s.J+1)) (e : Sph s.n) : (fun _ => e) ∈ levelSupport D r.t true i := by
  have _ := s.levelNeZero hs true i
  have ht : r.t.Valid := hr.2.2.2.2.1
  have hτ : 0 < r.t.τ := ht.2.2.2.2.1
  refine CalConstantSupport.proof s hs D r hr hD true i _ (fun b => by simpa [chord] using hτ)
    fun x => ?_
  have h0 : r.t.Ezero (fun _ : Site (s.sideAt true i) (s.sideAt true i) => e) x = 0 := by
    refine Finset.sum_eq_zero fun b _ => ?_
    have hp : (0 : ℝ)^Compact.p = 0 := Real.zero_rpow (by unfold Compact.p; norm_num)
    simp [chord, hp]
  unfold Tests.χ
  rw [h0, zero_div]
  exact r.t.cut.one 0 zero_le_one

theorem norm_harmonic_unit {n : ℕ} (hn : 2 ≤ n) (l : ℕ) (e : Sph n) :
    ‖harmonic l (e : Amb n)‖ = 1 := by
  obtain ⟨P, c, h⟩ := Bg.Harmonics.proof n l hn
  rw [← (Bg.HarmonicDefs.proof n l P c h).2 e]
  exact h.2.2 e

/-- The remainder of a regular family vanishes at alignment, reads only its patch and is C¹
near the good patches. P2:L4915–4919. -/
theorem remainder_regular {l : ℕ} (S : SmoothTests s l) {mode : Option Bool}
    {i₀ i₁ : Fin (s.J+1)} {m : ℕ} {ε B : ℝ} (hS : S.Regular hs mode i₀ i₁ m ε B)
    (i : Fin (s.J+1)) (h0 : i₀ < i) (h1 : i ≤ i₁) (x : s.LevelSite true i) :
    (∀ e : Sph s.n, S.remainder i x (fun _ => e) = 0) ∧
    (∀ V V', Set.EqOn V V' (Compact.ball x m) →
      S.remainder i x V = S.remainder i x V') ∧
    (letI := s.levelNeZero hs true i
     ∃ U : Set (s.LevelSite true i → Amb s.n), IsOpen U ∧
       (∀ V, cancelGood i x m ε V → Bg.ambientConfig V ∈ U) ∧
       ContDiffOn ℝ 1 (normalizedExtension (S.remainder i x)) U) := by
  have _ := s.levelNeZero hs true i
  obtain ⟨-, -, hloc, hconst, -, -, U, hU, hmem, hsmooth⟩ := hS i h0 h1 x
  have hn : 2 ≤ s.n := le_trans (by norm_num) hs.1
  refine ⟨fun e => ?_, fun V V' h => ?_, ?_⟩
  · simp only [Cal.SmoothTests.remainder, hconst e, sub_self]
  · simp only [Cal.SmoothTests.remainder, hloc V V' h, h (self_mem_patch x m)]
  set W : Set (s.LevelSite true i → Amb s.n) := {w | ∀ z, w z ≠ 0} with hW
  have hWo : IsOpen W := by
    rw [hW, Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun z => isOpen_ne.preimage (continuous_apply z)
  refine ⟨U ∩ W, hU.inter hWo, fun V hV => ⟨hmem V hV, fun z => ?_⟩, ?_⟩
  · exact Metric.ne_of_mem_sphere (V z).2 one_ne_zero
  have hh : ContDiffOn ℝ 1 (fun w : s.LevelSite true i → Amb s.n => harmonic l (w x))
      (U ∩ W) := fun w hw =>
    ((SpinContraction.harmonic_contDiffAt_nonzero hn (hw.2 x)).comp w
      (contDiff_apply ℝ (Amb s.n) x).contDiffAt).contDiffWithinAt
  refine ((hsmooth.mono Set.inter_subset_left).sub
    (hh.const_smul (S.coeff i x))).congr fun w hw => ?_
  have hw' : ∀ z, w z ≠ 0 := hw.2
  have he : harmonic l (hat (w x)) = harmonic l (w x) :=
    SpinContraction.harmonic_pos_smul l (inv_pos.mpr (norm_pos_iff.mpr (hw' x))) _
  simp only [normalizedExtension, dite_eq_left hw', Cal.SmoothTests.remainder]
  rw [← he]
  rfl

end SigmaModel.CalCancelAnalytic
