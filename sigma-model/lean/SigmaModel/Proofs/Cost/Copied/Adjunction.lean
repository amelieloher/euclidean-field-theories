module

public import SigmaModel.Proofs.Cost.Copied.Fields
public import SigmaModel.Proofs.Cost.Copied.Support

/-! The conditional adjunction for the primitive, CostCopiedBound L4940–L4947. -/

public section

open MeasureTheory
open scoped ENNReal Matrix
namespace SigmaModel.CostCopied
open FormCalc

variable {n L J : ℕ} [NeZero L] {t : ℕ → ℕ} [∀ i, NeZero (t i)]
local notation "X" => rectChain t t
local notation "G" => Site (t 0) (t 0)
local notation "Ω" => Config G n

/-- Combine the coefficient estimates for the primitive with conditional adjunction.
The inactive indices are zero fields; all active coefficients use the same lift. -/
theorem primitive_adjoint (hAdj : CostCopiedAdjoint.Stmt)
    (R : PinRun n L) (k : Fin (J + 1))
    (A : (X).LocHistory J n → LiftLabel ((X).Grp k) n → ℝ)
    (S : Set ((X).Grp k)) (hA : PinStart X k S A)
    (hReady : PinFibreReady R k A)
    (hError : ∀ i : Fin J, i.val < k.val → (X).IsLocFuture i.val (R.error X k A i))
    (hId : PinConditionalIdentity R k A)
    (Q : Finset G) (hFits : PinFits R X k A Q)
    (r m : ℝ) (hβ : 0 < R.beta) (hr : 0 < r) (hm : 1 < m)
    (a b : Fin J → ℝ) (hab : ∀ i, 0 ≤ a i ∧ 0 ≤ b i)
    (hPair : ∀ v, IsExteriorWeight (torusLaw R.beta (t 0) (t 0) n) Q m v →
      ∀ (V : Ω → Idx G n 1 → ℝ) (dV : Ω → Idx G n 2 → ℝ),
      Measurable V → Measurable dV →
      (∀ᵐ η ∂torusLaw R.beta (t 0) (t 0) n,
        IsClass (boxCls R.beta Q V η) (boxArr Q V η) ∧
        IsClass (boxCls R.beta Q dV η) (boxArr Q dV η) ∧
        WithLp.toLp 2 (boxCls R.beta Q V η, boxCls R.beta Q dV η) ∈
          extGraph ℝ (condLaw R.beta Q η) (fun _ => r / Real.sqrt R.beta) 1) →
      costOneTestNorm R.beta Q V dV ≤ 1 →
      (∫⁻ η, hodgeEnergy (fun _ : Q => r / Real.sqrt R.beta) (boxCls R.beta Q dV η)
        ∂torusLaw R.beta (t 0) (t 0) n) ≤ 1 →
      ∀ i : Fin J, i.val < k.val →
        |costBoxPairing R.beta Q v ((X).pinHatTwo R.lift R.grid R.strength i
          (R.tensor X k A i)) dV| ≤ a i ∧
        |costBoxPairing R.beta Q v ((X).pinHatOne R.lift R.grid R.strength i
          (R.error X k A i)) V| ≤ b i) :
    slowNorm R.beta r Q (2 * m) ((X).pinHatOne R.lift R.grid R.strength k A)
      (torusLaw R.beta (t 0) (t 0) n) ≤
        ENNReal.ofReal (∑ i, (Real.sqrt R.beta / r * a i + b i)) := by
  classical
  obtain ⟨hn, ht, -, hcompat, ⟨Ag, hreg⟩, _, hsteps, hcoeff⟩ := hReady
  let ν := torusLaw R.beta (t 0) (t 0) n
  let U := (X).pinHatOne R.lift R.grid R.strength k A
  let T (i : Fin J) := if i.val < k.val then
    (X).pinHatTwo R.lift R.grid R.strength i (R.tensor X k A i) else 0
  let E (i : Fin J) := if i.val < k.val then
    (X).pinHatOne R.lift R.grid R.strength i (R.error X k A i) else 0
  have hν := LocReflectionProof.rectangular_marginal_zero (n := n) t t
    R.grid R.strength R.beta (by omega)
  let : IsProbabilityMeasure ((X).locHistoryLaw (n := n) R.grid R.strength R.beta J) :=
    (LocHistoryMarginals.proof n hn R.grid Ag R.strength R.beta J X hcompat hreg).1
  let : CompactSpace (Sph n) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  have hstep (i : ℕ) (hi : i < k.val) (a c) :
      Continuous (fun q : (X).LocHistory J n => (X).liftHistoryStep R.lift q i a c) :=
    pinSmooth_continuous (hsteps ⟨i, by omega⟩ hi a c)
  have hprod (i : ℕ) (hi : i ≤ k.val) :=
    pinProduct_continuous R.lift k.val hstep i hi
  have hU : Measurable U ∧ MemLp (fun q => arr (U q)) (ENNReal.ofReal (2 * m)) ν := by
    have hAF (a : LiftLabel ((X).Grp k) n) : Continuous (fun q => A q a) :=
      pinSmooth_continuous (hA.2.1 a)
    have h := one_moments R.lift R.grid R.strength Ag R.beta (by omega : 2 ≤ n)
      hreg k A (hprod k le_rfl) (2 * m) (by linarith)
      (fun a => ⟨(hAF a).measurable,
        (hAF a).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)⟩)
    rwa [hν] at h
  have hTE (i : Fin J) : (Measurable (T i) ∧ MemLp (fun q => arr (T i q)) 2 ν) ∧
      (Measurable (E i) ∧ MemLp (fun q => arr (E i q)) 2 ν) := by
    by_cases hi : i.val < k.val
    · have hc (a c : LiftLabel ((X).Grp i) n) :
          Continuous (fun q => R.tensor X k A i q a c) :=
        pinSmooth_continuous ((hcoeff i hi).2.2.1 a c)
      have hT := two_moments R.lift R.grid R.strength Ag R.beta (by omega : 2 ≤ n)
        hreg i (R.tensor X k A i) (hprod i hi.le) 2 (by norm_num)
        (fun a c => ⟨(hc a c).measurable,
          (hc a c).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)⟩)
      have hE := one_moments R.lift R.grid R.strength Ag R.beta (by omega : 2 ≤ n)
        hreg i (R.error X k A i) (hprod i hi.le) 2 (by norm_num)
        (fun a => ⟨(future_eval _ (hError i hi) a).1,
          by simpa [PinRun.law] using (hcoeff i hi).2.2.2 a⟩)
      simpa [T, E, hi, hν] using And.intro hT hE
    · have hzero (d : ℕ) : (fun _ : Ω => arr (0 : Idx G n d → ℝ)) = 0 := by
        funext q
        apply PiLp.ext
        intro I
        simp [arr]
      simp [T, E, hi, hzero]
      exact ⟨measurable_const, measurable_const⟩
  have hGraph := hId Q hFits
  have hSumT := boxCls_sum_ae (by omega : 0 < n) Q T (fun i => (hTE i).1.2)
  have hSumE := boxCls_sum_ae (by omega : 0 < n) Q E (fun i => (hTE i).2.2)
  have hAdjoint : ∀ᵐ η ∂ν, Bg.GraphAdjoint (extGraph ℝ (condLaw R.beta Q η) (fun _ => 1) 1)
      (∑ i, boxCls R.beta Q (T i) η) (boxCls R.beta Q U η - ∑ i, boxCls R.beta Q (E i) η) := by
    filter_upwards [hGraph, hSumT, hSumE] with η hη ht he
    rw [← ht, ← he]
    have hT' : (fun q I => ∑ i, T i q I) = (fun q => ∑ i, T i q) := by
      funext q I
      rw [Finset.sum_apply]
    have hE' : (fun q I => ∑ i, E i q I) = (fun q => ∑ i, E i q) := by
      funext q I
      rw [Finset.sum_apply]
    rw [hT', hE']
    have hT'' (q : Ω) (i : Fin J) : T i q = if i.val < k.val then
        (X).pinHatTwo R.lift R.grid R.strength i (R.tensor X k A i) q else 0 := by
      by_cases hi : i.val < k.val <;> simp [T, hi]
    have hE'' (q : Ω) (i : Fin J) : E i q = if i.val < k.val then
        (X).pinHatOne R.lift R.grid R.strength i (R.error X k A i) q else 0 := by
      by_cases hi : i.val < k.val <;> simp [E, hi]
    simpa only [hT'', hE'', U] using hη.2.2.2
  apply hAdj n (t 0) J hn ht R.beta r m hβ hr hm Q U T E hU.1
    (fun i => ⟨(hTE i).1.1, (hTE i).2.1⟩) hU.2
    (fun i => ⟨(hTE i).1.2, (hTE i).2.2⟩) hAdjoint a b hab
  intro v hv V dV hV hdV hG hNorm hEnergy i
  by_cases hi : i.val < k.val
  · simpa [T, E, hi] using hPair v hv V dV hV hdV hG hNorm hEnergy i hi
  · have hz (d : ℕ) (η : Ω) :
        boxCls R.beta Q (0 : Ω → Idx G n d → ℝ) η = 0 := by
      have he : boxArr Q (0 : Ω → Idx G n d → ℝ) η = fun _ _ => 0 := rfl
      unfold boxCls
      rw [he]
      simpa using CostBudget.cls_finsetSum (ν := condLaw R.beta Q η)
        (∅ : Finset Unit) (fun _ => fun _ _ : _ => (0 : ℝ)) (by simp)
    simp only [T, E, hi, ite_false, costBoxPairing, hz, inner_zero_right, mul_zero,
      integral_zero, abs_zero]
    exact hab i

end SigmaModel.CostCopied
