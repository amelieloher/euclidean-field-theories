module

public import SigmaModel.Statements.Model.ResponseDual
import SigmaModel.Proofs.Bg.Forms.Links.LinkFields
import SigmaModel.Proofs.Bg.Forms.Links.LinkRelations
import SigmaModel.Proofs.Bg.Forms.Penalty.ConstantSpeed
import SigmaModel.Proofs.Bg.Forms.Penalty.MinPairResidual
import SigmaModel.Proofs.Bg.Forms.Penalty.LinkCosts

/-! The weak Hodge resolvent and its value, L232–L239, L400–L402. -/

public section

open MeasureTheory
open scoped InnerProductSpace

namespace SigmaModel
open Bg FormCalc Bg.FormLinks Bg.Penalty

namespace ModelForms

variable {ι : Type} [Fintype ι] {n : ℕ} {ν : Measure (Config ι n)} [IsFiniteMeasure ν]

private theorem hodge_mem_iff (c : ℝ) (hc : c ≠ 0) (V : FormSp ℝ ν 1)
    (F : FormSp ℝ ν 0) (T : FormSp ℝ ν 2) :
    (GraphAdjoint (extGraph ℝ ν (fun _ => 1) 0) V F ∧
      WithLp.toLp 2 (V, T) ∈ extGraph ℝ ν (fun _ => 1) 1) ↔
      WithLp.toLp 2 (V, WithLp.toLp 2 (c • F, c • T)) ∈
        hodgeGraph ℝ ν (fun _ => c) 0 := by
  change (_ ∧ _) ↔
    (GraphAdjoint (extGraph ℝ ν (fun _ => c) 0) V (c • F) ∧
      WithLp.toLp 2 (V, c • T) ∈ extGraph ℝ ν (fun _ => c) 1)
  rw [constSpeed_adjoint_iff c hc]
  refine and_congr ?_ (constSpeed_mem_iff c hc V T)
  constructor
  · intro h P hP
    change ⟪c • F, P.fst⟫_ℝ = ⟪c • V, P.snd⟫_ℝ
    rw [real_inner_smul_left F P.fst c, real_inner_smul_left V P.snd c, h P hP]
  · intro h P hP
    have he := h P hP
    change ⟪c • F, P.fst⟫_ℝ = ⟪c • V, P.snd⟫_ℝ at he
    rw [real_inner_smul_left F P.fst c, real_inner_smul_left V P.snd c,
      mul_right_inj' hc] at he
    exact he

private theorem field_hodge_mem (c : ℝ) (hc : c ≠ 0)
    {α : Config ι n → ι → Amb n} {b : Config ι n → ι → ι → Fin n → Fin n → ℝ}
    {f : Config ι n → ℝ} (hα : IsOneForm ν α) (hb : IsTwoForm ν b) (hf : MemLp f 2 ν) :
    (IsExterior ν α b ∧ IsDivergence ν α f) ↔
      WithLp.toLp 2 (oneCls ℝ ν α, WithLp.toLp 2 (c • funCls ν f, c • twoCls ν b)) ∈
        hodgeGraph ℝ ν (fun _ => c) 0 := by
  obtain ⟨_, he, hd⟩ := LinkRelations.proof ι n ν
  rw [he _ _ hα hb, hd _ _ hα hf, and_comm]
  exact hodge_mem_iff c hc _ _ _

private theorem hodge_pair_rep (c : ℝ) (hc : c ≠ 0)
    (p : WithLp 2 (FormSp ℝ ν 1 × PairSp ℝ ν 0))
    (hp : p ∈ hodgeGraph ℝ ν (fun _ => c) 0) :
    ∃ α b f, IsExterior ν α b ∧ IsDivergence ν α f ∧
      p = WithLp.toLp 2 (oneCls ℝ ν α, WithLp.toLp 2 (c • funCls ν f, c • twoCls ν b)) := by
  obtain ⟨_, _, _, ha, hb, _, hf⟩ := LinkFields.proof ι n ν
  obtain ⟨α, hα, heα⟩ := ha p.fst
  obtain ⟨b, hB, heb⟩ := hb (c⁻¹ • p.snd.snd)
  obtain ⟨f, hF, hef⟩ := hf (c⁻¹ • p.snd.fst)
  have he : WithLp.toLp 2
      (oneCls ℝ ν α, WithLp.toLp 2 (c • funCls ν f, c • twoCls ν b)) = p := by
    rw [← heα, ← heb, ← hef, smul_smul, smul_smul, mul_inv_cancel₀ hc, one_smul, one_smul]
    rfl
  obtain ⟨hE, hD⟩ := (field_hodge_mem c hc hα hB hF).2 (he ▸ hp)
  exact ⟨α, b, f, hE, hD, he.symm⟩

omit [IsFiniteMeasure ν] in
private theorem empty_hodge_pairing [IsEmpty ι] (U : Config ι n → ι → Amb n)
    {s : ℝ} (hs : 0 < s) : hodgePairing ν s U = 0 := by
  unfold hodgePairing
  have hmax : IsGreatest {v | ∃ a d g, IsExterior ν a d ∧ IsDivergence ν a g ∧
    v = 2 * ∫ q, ∑ x, ⟪U q x, a q x⟫_ℝ ∂ν - oneFormSq ν a -
      s * (∫ q, g q ^ 2 ∂ν + twoFormSq ν d)} 0 := by
    have hE0 : IsExterior ν 0 0 := by
      refine ⟨?_, ?_, fun ε hε => ⟨⟨0, contDiff_const⟩, ?_⟩⟩
      · exact ⟨fun x => isEmptyElim x, fun _ x => isEmptyElim x⟩
      · exact ⟨fun x => isEmptyElim x, fun _ x => isEmptyElim x,
          fun _ x => isEmptyElim x⟩
      · simpa [oneFormSq, twoFormSq] using hε
    have hD0 : IsDivergence ν 0 0 := by
      refine ⟨hE0.1, MemLp.zero, fun g => ?_⟩
      simp
    refine ⟨⟨0, 0, 0, hE0, hD0, by simp [oneFormSq, twoFormSq]⟩, ?_⟩
    rintro _ ⟨a, d, g, _, _, rfl⟩
    simp only [Fintype.sum_empty, integral_zero, mul_zero, zero_sub, oneFormSq, twoFormSq,
      zero_div, sub_zero, add_zero, neg_nonpos]
    exact mul_nonneg hs.le (integral_nonneg fun _ => sq_nonneg _)
  exact hmax.isLUB.csSup_eq ⟨_, hmax.1⟩

private theorem hodge_weak {U : Config ι n → ι → Amb n} (hU : IsOneForm ν U)
    {s : ℝ} (hs : 0 < s) :
    ∃ α b f, IsExterior ν α b ∧ IsDivergence ν α f ∧
      (∀ α' b' f', IsExterior ν α' b' → IsDivergence ν α' f' →
        (∫ q, ∑ x, inner ℝ (U q x) (α' q x) ∂ν) =
          (∫ q, ∑ x, inner ℝ (α q x) (α' q x) ∂ν) +
            s * ((∫ q, f q * f' q ∂ν) +
              ∫ q, (∑ x, ∑ y, ∑ i, ∑ j, b q x y i j * b' q x y i j) / 2 ∂ν)) ∧
      hodgePairing ν s U = ∫ q, ∑ x, inner ℝ (U q x) (α q x) ∂ν := by
  let c := Real.sqrt s
  have hc : 0 < c := Real.sqrt_pos.2 hs
  let G := hodgeGraph ℝ ν (fun _ => c) 0
  let u := oneCls ℝ ν U
  let p := minPair G u
  have hp := (MinPairResidual.proof ℝ _ _ G u).2.1
  obtain ⟨α, b, f, hE, hD, he⟩ := hodge_pair_rep c hc.ne' p hp.1
  have ha := one_isClass hE.1
  have hb := two_isClass hE.2.1
  have hf := fun_isClass hD.2.1
  refine ⟨α, b, f, hE, hD, ?_, ?_⟩
  · intro α' b' f' hE' hD'
    let v := WithLp.toLp 2
      (oneCls ℝ ν α', WithLp.toLp 2 (c • funCls ν f', c • twoCls ν b'))
    have hv : v ∈ G := (field_hodge_mem c hc.ne' hE'.1 hE'.2.1 hD'.2.1).1 ⟨hE', hD'⟩
    have h := hp.2 v hv
    change ⟪p.fst, v.fst⟫_ℝ + (1 : ℝ) * ⟪p.snd, v.snd⟫_ℝ = ⟪u, v.fst⟫_ℝ at h
    rw [he, one_mul, WithLp.prod_inner_apply] at h
    change ⟪oneCls ℝ ν α, oneCls ℝ ν α'⟫_ℝ +
      (⟪c • funCls ν f, c • funCls ν f'⟫_ℝ +
        ⟪c • twoCls ν b, c • twoCls ν b'⟫_ℝ) = ⟪u, oneCls ℝ ν α'⟫_ℝ at h
    rw [real_inner_smul_left (funCls ν f) (c • funCls ν f') c,
      real_inner_smul_right (funCls ν f) (funCls ν f') c,
      real_inner_smul_left (twoCls ν b) (c • twoCls ν b') c,
      real_inner_smul_right (twoCls ν b) (twoCls ν b') c] at h
    rw [one_pairing ha (one_isClass hE'.1), fun_pairing hf (fun_isClass hD'.2.1),
      two_pairing hb (two_isClass hE'.2.1)] at h
    have h1 := one_pairing (one_isClass hU) (one_isClass hE'.1)
    change ⟪u, oneCls ℝ ν α'⟫_ℝ = _ at h1
    rw [h1] at h
    have hc2 : c * c = s := by dsimp [c]; rw [← pow_two, Real.sq_sqrt hs.le]
    rw [← mul_assoc, ← mul_assoc, hc2] at h
    linarith
  · have hval := (MinPairResidual.proof ℝ _ _ G u).2.2.2
    change ‖p‖ ^ 2 = ⟪u, p.fst⟫_ℝ at hval
    have hef : p.fst = oneCls ℝ ν α := congrArg WithLp.fst he
    rw [hef] at hval
    rw [show ⟪u, oneCls ℝ ν α⟫_ℝ = _ from one_pairing (one_isClass hU) ha] at hval
    by_cases hcard : 0 < Fintype.card ι
    · rw [← hval]
      exact (LinkCosts.proof ι n ν hcard).2 U hU s hs
    · let : IsEmpty ι := Fintype.card_eq_zero_iff.mp (by omega)
      have hzero : (∫ q, ∑ x, ⟪U q x, α q x⟫_ℝ ∂ν) = 0 := by simp
      rw [hzero]
      exact empty_hodge_pairing U hs

end ModelForms

theorem HodgeResolvent.proof : HodgeResolvent.Stmt := by
  intro n hn β hβ
  constructor
  · intro t w _ _ ht hw U hU s hs
    exact ModelForms.hodge_weak hU hs
  · intro t w Q η U hU s hs
    let := isProbabilityMeasure_condLaw (by omega : 0 < n) β Q η
    exact ModelForms.hodge_weak hU hs

end SigmaModel





