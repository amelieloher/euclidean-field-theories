module

public import SigmaModel.Statements.Cal.EntropySteps
public import SigmaModel.Statements.Cal.Sampling
public import SigmaModel.Statements.Cal.Assembly

/-!
# Division of `CalEntropyReverse`, P2:L4756–4778
A Gaussian bound on the exponential moments of sums of window tests under the reverse kernel, and
the entropy estimate which follows from it by the Gibbs variational inequality. No separation of
the windows and no error in the radius is needed in the reverse direction.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal

namespace SigmaModel

open Compact Stiff Cal

noncomputable section

universe u

/-- Exponential moments of window sums under one reverse step at bounded depth. The residual
field is revealed block by block: the increments decay with the distance to the windows
(`CalPinnedOneSite`, `HistoryLocalAgreement`), so their squares sum to a multiple of m. Given the
residual field, the histories have the bound of `CalHistoryMGF`. The initial threshold H₀ precedes
the depth and the windows; B and t₀ may depend on H. P2:L4756–4777. -/
def CalReverseMGF.Stmt : Prop :=
  ForLargeRules fun r =>
    ∃ H₀ : ℝ, 1 ≤ H₀ ∧ ∀ H ≥ H₀, ∀ k diam mult : ℕ,
    ∃ B t₀ : ℝ, 0 < B ∧ 0 < t₀ ∧
    ∀ (s : Schedule) (hs : s.Valid) (D : Chain s hs), s.H = H →
    ∀ E : Reference D true, E.Valid r →
    ∀ tr : Transition s, ¬ tr.isForward → depth tr.source ≤ k → depth tr.target ≤ k →
    ∀ m : ℕ, 0 < m → ∀ A : Fin m → Finset (s.LevelSite true tr.target),
      tr.windowsValid true A diam mult →
    ∀ᵐ v ∂E.P.map (tr.input E), ∀ f : ∀ a, Config (A a) s.n → ℝ,
      (∀ a, Measurable (f a) ∧ ∀ x, |f a x| ≤ 1) →
      let F := fun q : Level s true tr.target => ∑ a, f a (restrictField (A a) q)
      ∀ t : ℝ, |t| ≤ t₀ →
        Real.log (∫ q, Real.exp (t*(F q - ∫ q', F q' ∂tr.kernel E v)) ∂tr.kernel E v) ≤ B*m*t^2

/-- Exponential moments give an entropy bound for the mean variation distance of the windows.
The tests of the windows are chosen measurably in the input (countable generation); then the
variational inequality is optimised in t, and the entropies of the conditional laws are
integrated. A statement on arbitrary kernels. P2:L4771–4778. -/
def CalMGFPinsker.Stmt : Prop :=
  ∀ B t₀ : ℝ, 0 < B → 0 < t₀ → ∃ Cs : ℝ, 0 < Cs ∧
  ∀ (W : Type u) (Y : Type) [MeasurableSpace W] [MeasurableSpace Y] (m : ℕ), 0 < m →
  ∀ (X : Fin m → Type) [∀ a, MeasurableSpace (X a)]
    [∀ a, MeasurableSpace.CountablyGenerated (X a)]
    (read : ∀ a, Y → X a), (∀ a, Measurable (read a)) →
  ∀ (μ ν : Measure W) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (η κ : Kernel W Y) [IsMarkovKernel η] [IsMarkovKernel κ],
    klDiv (μ ⊗ₘ η) (ν ⊗ₘ κ) ≠ ∞ →
    (∀ᵐ w ∂ν, ∀ f : ∀ a, X a → ℝ, (∀ a, Measurable (f a) ∧ ∀ x, |f a x| ≤ 1) →
      ∀ t : ℝ, |t| ≤ t₀ →
        Real.log (∫ y, Real.exp (t*((∑ a, f a (read a y)) - ∫ y', ∑ a, f a (read a y') ∂κ w))
          ∂κ w) ≤ B*m*t^2) →
    (∀ a, Measurable fun w => Bg.tv ((η.map (read a)) w) ((κ.map (read a)) w)) ∧
    (∑ a, ∫ w, (Bg.tv ((η.map (read a)) w) ((κ.map (read a)) w)).toReal ∂μ) / m ≤
      Real.sqrt (Cs*(klDiv (μ ⊗ₘ η) (ν ⊗ₘ κ)).toReal/m)

private theorem measurable_output {r : Rules} {s : Schedule} {hs : s.Valid} {D : Chain s hs}
    {E : Reference D true} (law : CalSamplingLaw.Stmt) (hr : r.Valid) (hE : E.Valid r)
    (i : Fin (s.J+1)) :
    Measurable (output (R := s.sideAt true i) (K := s.mesh) E.samplers) := by
  have hC := hE.1
  have hn : 3 ≤ s.n := by rw [hC.1]; exact hr.1
  unfold Rules.Valid at hr
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, ha, hmesh, _⟩ := hr
  have hK : 2 ≤ s.mesh := by rw [hC.2.2.1]; exact hmesh
  have hleg : 3 ≤ s.sideAt true i.val / s.mesh := by
    rw [hC.2.2.1]; exact hC.2.2.2.2.2.1 true i.val (by omega)
  have : NeZero (s.sideAt true i.val) := s.levelNeZero hs true i
  have : NeZero (s.sideAt true i.val / s.mesh) := ⟨by omega⟩
  obtain ⟨cK, hcK, hS⟩ := hE.2.2.1
  exact (law s.n hn s.mesh (s.sideAt true i.val) hK hleg r.a₂ r.cut ha.le cK hcK
    E.samplers hS (fun _ => 0) measurable_const ⟨0, by simp⟩).1

private theorem measurable_input {r : Rules} {s : Schedule} {hs : s.Valid} {D : Chain s hs}
    {E : Reference D true} (law : CalSamplingLaw.Stmt) (hr : r.Valid) (hE : E.Valid r) :
    ∀ tr : Transition s, ¬ tr.isForward → Measurable (tr.input E)
  | .backward _, _ => (measurable_pi_apply _).comp measurable_fst.snd
  | .forward _, h => absurd trivial h
  | .append _ false, h => absurd trivial h
  | .append i true, _ => by
      have h : Measurable fun z : Run s true => z.ωApp i :=
        (measurable_pi_apply i).comp measurable_snd.snd
      exact (measurable_output law hr hE i).comp h
  | .terminal false, h => absurd trivial h
  | .terminal true, _ => by
      have h : Measurable fun z : Run s true => z.ω := measurable_snd.fst
      exact (measurable_output law hr hE _).comp h

private theorem measurable_result {s : Schedule} {hs : s.Valid} {D : Chain s hs}
    (E : Reference D true) :
    ∀ tr : Transition s, ¬ tr.isForward → Measurable (tr.result E)
  | .backward _, _ => (measurable_pi_apply _).comp measurable_fst.snd
  | .forward _, h => absurd trivial h
  | .append _ false, h => absurd trivial h
  | .append _ true, _ => (measurable_pi_apply _).comp measurable_fst.snd
  | .terminal false, h => absurd trivial h
  | .terminal true, _ => (measurable_pi_apply _).comp measurable_fst.snd

private theorem markov_kernel {s : Schedule} {hs : s.Valid} {D : Chain s hs}
    {E : Reference D true} (h : E.Markov) :
    ∀ tr : Transition s, ¬ tr.isForward → IsMarkovKernel (tr.kernel E)
  | .backward i, _ => h.2.2.2.1 i
  | .forward _, h' => absurd trivial h'
  | .append _ false, h' => absurd trivial h'
  | .append i true, _ => h.2.2.2.2.1 i
  | .terminal false, h' => absurd trivial h'
  | .terminal true, _ => h.2.2.1

/-- P2:L4756–4778. The measurability of the sampled output is the only use of the sampling law. -/
theorem calEntropyReverse_of (sampling : CalSamplingLaw.Stmt) (mgf : CalReverseMGF.Stmt)
    (pin : CalMGFPinsker.Stmt.{u}) : CalEntropyReverse.Stmt.{u} := by
  unfold CalReverseMGF.Stmt at mgf
  unfold CalEntropyReverse.Stmt EntropyPinskerFor
  refine Cal.forLargeRules_mono ?_ mgf
  rintro r hr ⟨H₀, hH₀, mgf⟩
  refine ⟨H₀, hH₀, fun H hH k diam mult => ?_⟩
  obtain ⟨B, t₀, hB, ht₀, mgf⟩ := mgf H hH k diam mult
  obtain ⟨Cs, hCs, pin⟩ := pin B t₀ hB ht₀
  refine ⟨1, 1, one_pos, one_pos, fun radius _ => ⟨Cs, hCs, ?_⟩⟩
  intro s hs D hHs E hE tr hdir hk hk' m hm A hA Z _ aux haux inp out K hK T hT hTE hkl η hη hTη
    cost
  have hdir' : ¬ tr.isForward := hdir
  have hin : Measurable (tr.input E) := measurable_input sampling hr hE tr hdir'
  have hinp : Measurable inp := hin.prodMk haux
  have hpair : Measurable fun z => (inp z, out z) :=
    hinp.prodMk (measurable_result E tr hdir')
  have hEP : IsProbabilityMeasure E.P := hE.2.2.2.1.1
  have hKm : IsMarkovKernel (tr.kernel E) := markov_kernel hE.2.2.2.1 tr hdir'
  have h1 : IsProbabilityMeasure (T.map inp) := inferInstance
  have h2 : IsProbabilityMeasure (E.P.map inp) :=
    inferInstance
  have hle : klDiv ((T.map inp) ⊗ₘ η) ((E.P.map inp) ⊗ₘ K) ≤ klDiv T E.P := by
    rw [← hTη, ← hK]
    exact klDiv_map_le _ _ hpair
  have hae : ∀ᵐ w ∂E.P.map inp, ∀ f : ∀ a, Config (A a) s.n → ℝ,
      (∀ a, Measurable (f a) ∧ ∀ x, |f a x| ≤ 1) → ∀ t : ℝ, |t| ≤ t₀ →
        Real.log (∫ y, Real.exp (t*((∑ a, f a (restrictField (A a) y)) -
          ∫ y', ∑ a, f a (restrictField (A a) y') ∂K w)) ∂K w) ≤ B*m*t^2 := by
    have h := mgf s hs D hHs E hE tr hdir' hk hk' m hm A hA
    have hfst : (E.P.map inp).map Prod.fst = E.P.map (tr.input E) := by
      rw [Measure.map_map measurable_fst hinp]; rfl
    rw [← hfst] at h
    filter_upwards [ae_of_ae_map measurable_fst.aemeasurable h] with w hw
    exact hw
  obtain ⟨hmeas, hbound⟩ := pin _ _ m hm (fun a => Config (A a) s.n)
    (fun a => restrictField (A a))
    (fun a => Measurable.of_eval fun x : A a => measurable_pi_apply x.val)
    (T.map inp) (E.P.map inp) η K (hle.trans_lt (lt_top_iff_ne_top.mpr hkl)).ne hae
  refine ⟨hmeas, hbound.trans ?_⟩
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have h3 : Real.sqrt (Cs*(klDiv ((T.map inp) ⊗ₘ η) ((E.P.map inp) ⊗ₘ K)).toReal/m) ≤
      Real.sqrt (Cs*(klDiv T E.P).toReal/m) := by
    refine Real.sqrt_le_sqrt (div_le_div_of_nonneg_right ?_ hm'.le)
    exact mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hkl hle) hCs.le
  linarith [Real.exp_pos (-1*(radius : ℝ))]

end
end SigmaModel
