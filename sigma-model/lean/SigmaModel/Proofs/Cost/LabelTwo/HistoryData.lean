module

public import SigmaModel.Proofs.Cost.LabelTwo.Stages
public import SigmaModel.Proofs.Cost.LabelTwo.HatField
public import SigmaModel.Proofs.Tools.History.Norms

/-! Constructing the averaged coefficient and its resampling bounds from LiftResample,
L4878–L4892. -/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.CostLabelTwo

variable {n L J k : ℕ} {φ : ℝ → ℝ} {t : ℕ → ℕ} [∀ i, NeZero (t i)]
local notation "X" => rectChain t t
local notation "G" => Site (t 0) (t 0)
local notation "Label" => Site (t (0 + k)) (t (0 + k))
local notation "Ω" => Config G n

/-- The norm of a forward mean is bounded by the prescribed history norm, and the
resampling regions are the unions of at most eighteen aligned cells. -/
@[expose] noncomputable def copyDataOfHistory (hn : 3 ≤ n) (hL : 2 ≤ L)
    (g : ℕ → StepGrid) (A : ℕ → ℝ) (b : ℕ → ℝ) (β q qF acc C : ℝ)
    (hg : g = fun _ => ordinaryGrid φ L)
    (hX : (X).IsCompatible (fun _ => ordinaryGrid φ L) J)
    (hk : k ≤ J) (hr : ∀ i < J, (g i).IsRegular A ∧ 0 < b i)
    (hq : 1 ≤ q) (hqF : 2 * q ≤ qF) (ha : 0 ≤ acc) (hC : 0 ≤ C)
    (Q inner : Finset G)
    (hcollar : ∀ x ∈ inner, ∀ y, siteMaxDist y x ≤ L ^ k → y ∈ Q)
    (F : Label → Label → (X).LocHistory J n → ℝ)
    (hF : ∀ a b', Measurable (F a b') ∧
      MemLp (F a b') (ENNReal.ofReal qF) ((X).locHistoryLaw g b β J))
    (hsupp : ∀ a b' ω, F a b' ω ≠ 0 →
      square (blockOrigin (φ := φ) (L := L) k a) (L ^ k) ⊆ inner ∧
      square (blockOrigin (φ := φ) (L := L) k b') (L ^ k) ⊆ inner)
    (hres : ∀ l ≤ k, ∀ S : Finset ((X).Grp (0 + l)), S.card ≤ 18 → ∀ a b',
      let h := (X).liftHat g b (F a b')
      let Δ := h - liftExteriorAvg β ((X).liftResamplingSites g l S) h
      eLpNorm Δ (ENNReal.ofReal q) ((X).locMarginal g b β 0) ≤
        ENNReal.ofReal (C * (1 + (k - l : ℕ) : ℝ) ^ (-acc)) *
          eLpNorm (F a b') (ENNReal.ofReal (2 * q)) ((X).locHistoryLaw g b β J)) :
    CopyData n L J k φ t β q acc C Q inner := by
  classical
  let μ := (X).locHistoryLaw (n := n) g b β J
  let ν := torusLaw β (t 0) (t 0) n
  have hν := LocReflectionProof.rectangular_marginal_zero (n := n) t t g b β (by omega)
  have hcompat : (X).IsCompatible g J := hg.symm ▸ hX
  have : IsProbabilityMeasure μ := (LocHistoryMarginals.proof n hn g A b β J X hcompat hr).1
  have hq' : q ≤ qF := by linarith
  let f (a b' : Label) := (X).liftHat g b (F a b')
  let bound (a b' : Label) := lpNorm (F a b') (ENNReal.ofReal qF) μ
  have hmem (a b' : Label) : MemLp (F a b') (ENNReal.ofReal q) μ :=
    (hF a b').2.mono_exponent (ENNReal.ofReal_le_ofReal hq')
  refine ⟨hL, hX, hk, by omega, hq, ha, hC, hcollar, f, bound,
    fun _ _ => lpNorm_nonneg, ?_, ?_, ?_, ?_⟩
  · intro a b'
    exact liftHat_measurable A (by omega) β hr (hF a b').1
  · intro a b'
    have h := Tools.liftHat_memLp (n := n) (J := J) (rectChain t t) g b A
      (by omega) β hr q hq (F a b') (hmem a b')
    rw [hν] at h
    refine ⟨h.1, ?_⟩
    have he := ENNReal.toReal_mono (hmem a b').eLpNorm_ne_top h.2
    exact he.trans (lpNorm_exponent_mono hq' (hF a b').2)
  · intro a b' η h
    by_contra! hn
    have hall (ω : (X).LocHistory J n) : F a b' ω = 0 := by
      by_contra! hh
      have h' := hsupp _ _ _ hh
      exact hn h'.1 h'.2
    apply h
    unfold f TorusChain.liftHat
    simp [hall]
  · intro a b' l hl x y
    let S := neighbourLabels l x ∪ neighbourLabels l y
    have hS : S.card ≤ 18 :=
      (Finset.card_union_le _ _).trans (by
        have h1 := neighbourLabels_card l x
        have h2 := neighbourLabels_card l y
        omega)
    have hreg := expandedPair_eq (by omega : 0 < L) hX (hl.trans hk) x y
    rw [← hg] at hreg
    change expandedCell (φ := φ) (L := L) l x ∪ expandedCell (φ := φ) (L := L) l y =
      (X).liftResamplingSites g l S at hreg
    rw [hreg]
    have h := hres l hl S hS a b'
    rw [hν] at h
    have hF₂ : MemLp (F a b') (ENNReal.ofReal (2 * q)) μ :=
      (hF a b').2.mono_exponent (ENNReal.ofReal_le_ofReal hqF)
    have hfin : ENNReal.ofReal (C * (1 + (k - l : ℕ) : ℝ) ^ (-acc)) *
        eLpNorm (F a b') (ENNReal.ofReal (2 * q)) μ ≠ ∞ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hF₂.eLpNorm_ne_top
    have hh := ENNReal.toReal_mono hfin h
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), toReal_eLpNorm,
      toReal_eLpNorm] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left (lpNorm_exponent_mono hqF (hF a b').2)
      (by positivity))

end SigmaModel.CostLabelTwo
