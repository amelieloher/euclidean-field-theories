module

public import Phi44Eps.Statements.S5.FreeStateStatements
import Phi44Eps.Proofs.S5.CumulantSigns.Proof
import Phi44Eps.Proofs.S5.FreeInequalities.Passage
import Phi44Eps.Proofs.S5.FreeLaws.Embed
import Phi44Eps.Proofs.S5.FreeState.Volume
import Phi44Eps.Proofs.S5.Griffiths.Moments

/-!
# Free laws increase with the volume and the interaction

Paper `paper/phi44eps.tex`, lines 756, 861, 981–983, 1041 and 1740. A spin outside `Λ` is zero in the free law in `Λ`, so a moment or a cumulant of positive order with a site outside `Λ` is zero. At sites
in `Λ` the free law is compared with a ferromagnet on a larger set by `spinMoment_embed` and `signedCumulant_embed`. The free state is the limit along all finite sets.

* `spinMoment_boxLaw_le_of_injOn`, `signedCumulant_boxLaw_le_of_injOn`: a free law and a ferromagnet on any finite set into which `Λ` is mapped injectively, for instance a torus.
* `freeLawsIncrease`: the target.
-/

public section

open Finset MeasureTheory Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs

namespace FreeLaws

section Box

variable (g : ℝ≥0∞) (b : ℝ) (J : Site → ℝ) {Λ : Finset Site}

/-- The moments of the free law in `Λ` at sites of `Λ`. -/
theorem spinMoment_boxLaw_coe {ι : Type*} (s : Finset ι) (y : ι → Λ) :
    spinMoment (boxLaw g b J Λ 0) s (fun i => (y i : Site)) = spinMoment (ferroLaw g b (kernelMatrix J Λ) 0) s y := by
  rw [spinMoment, FreeState.integral_boxLaw _ _ _ _ _ (by fun_prop)]
  simp only [extendZero, coe_mem, dite_true]
  rfl

theorem spinMoment_boxLaw_of_notMem {ι : Type*} {s : Finset ι} {x : ι → Site} {i : ι} (hi : i ∈ s) (hx : x i ∉ Λ) :
    spinMoment (boxLaw g b J Λ 0) s x = 0 := by
  rw [spinMoment, FreeState.integral_boxLaw _ _ _ _ _ (by fun_prop)]
  have h0 (φ : Λ → ℝ) : ∏ i ∈ s, extendZero Λ φ (x i) = 0 := prod_eq_zero hi (by simp only [extendZero, hx, dite_false])
  simp only [h0, integral_zero]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem signedCumulant_boxLaw_coe (y : ι → Λ) :
    signedCumulant (boxLaw g b J Λ 0) (fun i => (y i : Site)) = signedCumulant (ferroLaw g b (kernelMatrix J Λ) 0) y := by
  unfold signedCumulant jointCumulant
  exact congrArg _ (sum_congr rfl fun π _ => congrArg _ (prod_congr rfl fun Q _ => spinMoment_boxLaw_coe g b J Q y))

theorem signedCumulant_boxLaw_of_notMem {x : ι → Site} {i : ι} (hx : x i ∉ Λ) : signedCumulant (boxLaw g b J Λ 0) x = 0 := by
  unfold signedCumulant jointCumulant
  refine mul_eq_zero_of_right _ (sum_eq_zero fun π _ => mul_eq_zero_of_right _ ?_)
  obtain ⟨Q, hQ, hi⟩ := π.exists_mem (mem_univ i)
  exact prod_eq_zero hQ (spinMoment_boxLaw_of_notMem g b J hi hx)

end Box

variable {g : ℝ≥0∞} {b b' : ℝ} {J J' : Site → ℝ} {Λ Λ' : Finset Site}

theorem spinMoment_boxLaw_nonneg (hgb : IsFerroParam g b) (hJ : IsInteractionKernel J) (Λ : Finset Site) {m : ℕ} (x : Fin m → Site) :
    0 ≤ spinMoment (boxLaw g b J Λ 0) univ x := by
  by_cases hx : ∀ i, x i ∈ Λ
  · lift x to Fin m → Λ using hx
    rw [spinMoment_boxLaw_coe]
    exact (((correlationInequalitiesGriffiths Λ g).1 b _ hgb (isFerromagnetic_kernelMatrix hJ Λ)).2 m m x x).1
  · obtain ⟨i, hi⟩ := not_forall.1 hx
    exact (spinMoment_boxLaw_of_notMem g b J (mem_univ i) hi).ge

theorem signedCumulant_boxLaw_nonneg (hgb : IsFerroParam g b) (hJ : IsInteractionKernel J) (Λ : Finset Site) {n : ℕ} (hn : 1 ≤ n)
    (x : Fin (2 * n) → Site) : 0 ≤ signedCumulant (boxLaw g b J Λ 0) x := by
  by_cases hx : ∀ i, x i ∈ Λ
  · lift x to Fin (2 * n) → Λ using hx
    rw [signedCumulant_boxLaw_coe]
    exact ((cumulantSigns Λ g (Fin (2 * n)) x (by simp) (by simp; omega)).1 b _ hgb (isFerromagnetic_kernelMatrix hJ Λ)).2
  · obtain ⟨i, hi⟩ := not_forall.1 hx
    exact (signedCumulant_boxLaw_of_notMem g b J hi).ge

/-! ### A free law and a ferromagnet on another set -/

section InjOn

variable {Y : Type} [Fintype Y] {F : Site → Y} {K : Matrix Y Y ℝ}

theorem spinMoment_boxLaw_le_of_injOn (hF : Set.InjOn F (Λ : Set Site)) (hgb : IsFerroParam g b) (hJ : IsInteractionKernel J) (hK : IsFerromagnetic K)
    (hb : b ≤ b') (hle : ∀ u ∈ Λ, ∀ v ∈ Λ, J (u - v) ≤ K (F u) (F v)) {m : ℕ} (x : Fin m → Site) :
    spinMoment (boxLaw g b J Λ 0) univ x ≤ spinMoment (ferroLaw g b' K 0) univ (F ∘ x) := by
  by_cases hx : ∀ i, x i ∈ Λ
  · lift x to Fin m → Λ using hx
    rw [spinMoment_boxLaw_coe]
    exact spinMoment_embed (f := fun u : Λ => F u) hF.injective hgb (isFerromagnetic_kernelMatrix hJ Λ) hK hb (fun u v => hle u u.2 v v.2) x
  · obtain ⟨i, hi⟩ := not_forall.1 hx
    rw [spinMoment_boxLaw_of_notMem g b J (mem_univ i) hi]
    exact (((correlationInequalitiesGriffiths Y g).1 b' K ⟨hgb.1, fun h => (hgb.2 h).trans_le hb⟩ hK).2 m m _ (F ∘ x)).1

theorem signedCumulant_boxLaw_le_of_injOn (hF : Set.InjOn F (Λ : Set Site)) (hgb : IsFerroParam g b) (hJ : IsInteractionKernel J) (hK : IsFerromagnetic K)
    (hb : b ≤ b') (hle : ∀ u ∈ Λ, ∀ v ∈ Λ, J (u - v) ≤ K (F u) (F v)) {n : ℕ} (hn : 1 ≤ n) (x : Fin (2 * n) → Site) :
    signedCumulant (boxLaw g b J Λ 0) x ≤ signedCumulant (ferroLaw g b' K 0) (F ∘ x) := by
  by_cases hx : ∀ i, x i ∈ Λ
  · lift x to Fin (2 * n) → Λ using hx
    rw [signedCumulant_boxLaw_coe]
    exact signedCumulant_embed (f := fun u : Λ => F u) hF.injective hgb (isFerromagnetic_kernelMatrix hJ Λ) hK hb (fun u v => hle u u.2 v v.2) hn x
  · obtain ⟨i, hi⟩ := not_forall.1 hx
    rw [signedCumulant_boxLaw_of_notMem g b J hi]
    exact ((cumulantSigns Y g (Fin (2 * n)) (F ∘ x) (by simp) (by simp; omega)).1 b' K ⟨hgb.1, fun h => (hgb.2 h).trans_le hb⟩ hK).2

end InjOn

/-! ### Two finite sets -/

theorem spinMoment_boxLaw_mono (hgb : IsFerroParam g b) (hJ : IsInteractionKernel J) (hJ' : IsInteractionKernel J') (hb : b ≤ b') (hle : ∀ x, J x ≤ J' x)
    (hΛ : Λ ⊆ Λ') {m : ℕ} (x : Fin m → Site) : spinMoment (boxLaw g b J Λ 0) univ x ≤ spinMoment (boxLaw g b' J' Λ' 0) univ x := by
  by_cases hx : ∀ i, x i ∈ Λ
  · lift x to Fin m → Λ using hx
    let f : Λ → Λ' := fun u => ⟨u, hΛ u.2⟩
    have hf : Function.Injective f := fun u v h => Subtype.ext (congrArg (fun w : Λ' => (w : Site)) h)
    have h1 := spinMoment_embed hf hgb (isFerromagnetic_kernelMatrix hJ Λ) (isFerromagnetic_kernelMatrix hJ' Λ') hb (fun u v => hle (u.1 - v.1)) x
    have h2 := spinMoment_boxLaw_coe g b' J' univ (f ∘ x)
    rw [spinMoment_boxLaw_coe]
    exact h1.trans_eq h2.symm
  · obtain ⟨i, hi⟩ := not_forall.1 hx
    rw [spinMoment_boxLaw_of_notMem g b J (mem_univ i) hi]
    exact spinMoment_boxLaw_nonneg ⟨hgb.1, fun h => (hgb.2 h).trans_le hb⟩ hJ' Λ' x

theorem signedCumulant_boxLaw_mono (hgb : IsFerroParam g b) (hJ : IsInteractionKernel J) (hJ' : IsInteractionKernel J') (hb : b ≤ b') (hle : ∀ x, J x ≤ J' x)
    (hΛ : Λ ⊆ Λ') {n : ℕ} (hn : 1 ≤ n) (x : Fin (2 * n) → Site) :
    signedCumulant (boxLaw g b J Λ 0) x ≤ signedCumulant (boxLaw g b' J' Λ' 0) x := by
  by_cases hx : ∀ i, x i ∈ Λ
  · lift x to Fin (2 * n) → Λ using hx
    let f : Λ → Λ' := fun u => ⟨u, hΛ u.2⟩
    have hf : Function.Injective f := fun u v h => Subtype.ext (congrArg (fun w : Λ' => (w : Site)) h)
    have h1 := signedCumulant_embed hf hgb (isFerromagnetic_kernelMatrix hJ Λ) (isFerromagnetic_kernelMatrix hJ' Λ') hb (fun u v => hle (u.1 - v.1)) hn x
    have h2 := signedCumulant_boxLaw_coe g b' J' (f ∘ x)
    rw [signedCumulant_boxLaw_coe]
    exact h1.trans_eq h2.symm
  · obtain ⟨i, hi⟩ := not_forall.1 hx
    rw [signedCumulant_boxLaw_of_notMem g b J hi]
    exact signedCumulant_boxLaw_nonneg ⟨hgb.1, fun h => (hgb.2 h).trans_le hb⟩ hJ' Λ' hn x

end FreeLaws

open FreeLaws FreeInequalities

/-- **Free laws increase with the volume and the interaction** (lines 756, 861, 981–983, 1041 and 1740). -/
theorem freeLawsIncrease : Phi44Eps.FreeLawsIncrease.Stmt := by
  intro g b b' J J' hgb hJ hJ' hb hle
  have hgb' : IsFerroParam g b' := ⟨hgb.1, fun h => (hgb.2 h).trans_le hb⟩
  refine ⟨fun m x => ?_, fun n x hn => ?_⟩
  · have h1 (Λ : Finset Site) : spinMoment (boxLaw g b J Λ 0) univ x ≤ spinMoment (freeState g b' J' 0) univ x :=
      ge_of_tendsto (tendsto_spinMoment hgb' hJ' univ x) ((eventually_ge_atTop Λ).mono fun _ hΛ => spinMoment_boxLaw_mono hgb hJ hJ' hb hle hΛ x)
    exact ⟨fun _ _ hΛ => spinMoment_boxLaw_mono hgb hJ hJ' hb hle hΛ x, h1, le_of_tendsto' (tendsto_spinMoment hgb hJ univ x) h1⟩
  · have h1 (Λ : Finset Site) : signedCumulant (boxLaw g b J Λ 0) x ≤ signedCumulant (freeState g b' J' 0) x :=
      ge_of_tendsto (tendsto_signedCumulant hgb' hJ' x) ((eventually_ge_atTop Λ).mono fun _ hΛ => signedCumulant_boxLaw_mono hgb hJ hJ' hb hle hΛ hn x)
    exact ⟨fun _ _ hΛ => signedCumulant_boxLaw_mono hgb hJ hJ' hb hle hΛ hn x, h1, le_of_tendsto' (tendsto_signedCumulant hgb hJ x) h1⟩

end Phi44Eps.Proofs
