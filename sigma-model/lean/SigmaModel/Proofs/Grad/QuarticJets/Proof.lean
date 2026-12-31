module

public import SigmaModel.Statements.Grad.LiftParts
public import SigmaModel.Proofs.Grad.QuarticJets.Estimate

/-!
# GradQuarticJets, P2:L2523–2536 and P2:L3110–3128

The supplied fine chart lets the mixed quartic estimate hold for every legal
block side in the statement. The assembly adapts the final proof in
`SigmaModel/Proofs/Stiff/Taylor/Proof.lean` in the sigma-model repository.

-/

public section

namespace SigmaModel

open SigmaModel.Compact SigmaModel.Stiff
open GradQuarticJets (Geo Pt)
open ConditionalTaylor (Consts JetData funs_exist)
open scoped Matrix

/-- The mixed quartic bound with a given fine chart, P2:L2523–2536. -/
theorem GradQuarticJets.proof : GradQuarticJets.Stmt := by
  intro d L hd _ trunc M M' p a B γ csp ha hB _ hcsp
  obtain ⟨S, _, hmom⟩ := CompactForce.radial_moment (a / 2) (by positivity) 2
  set r : ℝ := min (a / 8) (min (1 / 16) (csp / 8)) with hr
  have hr0 : 0 < r := lt_min (by positivity) (lt_min (by norm_num) (by positivity))
  have hr16 : r ≤ 1 / 16 := (min_le_right _ _).trans (min_le_left _ _)
  have hrsp : r ≤ csp / 8 := (min_le_right _ _).trans (min_le_right _ _)
  let M₀ : ℝ := 1 + ∑ j ∈ Finset.range 9, |M j|
  have hM₀ : 0 < M₀ := by positivity
  have hM (j : ℕ) (hj : j ≤ 8) : M j ≤ M₀ := by
    have h := Finset.single_le_sum (f := fun j => |M j|) (fun j _ => abs_nonneg _)
      (Finset.mem_range.mpr (show j < 9 by omega))
    exact (le_abs_self _).trans (h.trans (le_add_of_nonneg_left zero_le_one))
  let K : Consts :=
    { B := B
      a := a
      S := max 1 S
      r := r
      χ := trunc
      B_pos := hB
      a_pos := ha
      S_pos := le_max_left _ _
      r_nonneg := hr0.le
      r_le := min_le_left _ _
      r_le' := hr16
      moment := fun R _ x => (hmom R x).trans (le_max_right _ _) }
  obtain ⟨F⟩ := funs_exist d trunc
  obtain ⟨C, hC, hmain⟩ := Pt.main_bound (K := K) hd F hr0 hcsp hM₀ L hrsp
  set BS : ℝ := B * max 1 S with hBS
  have hBS0 : 0 ≤ BS := mul_nonneg hB.le (zero_le_one.trans (le_max_left _ _))
  set Z : ℝ := 16 + 128 * BS + 128 * BS ^ 2 with hZ
  have hZ0 : 0 < Z := by positivity
  refine ⟨r / 16, C, Z⁻¹, by positivity, hC, inv_pos.mpr hZ0, ?_⟩
  intro g D hgL hτ0 htr V hV E hinput
  obtain ⟨hg, ht, hbump, hstep, hprec, hquad, hb, hQ, hq, _, hE, _, _, _⟩ := hinput
  have hstep' : Pred.StepRegular D.tests.τ csp D.b (fun _ => M₀) M' p
      D.incoming.U D.incoming.K := by
    refine ⟨hstep.1, hstep.2.1, hstep.2.2.1, fun m hm hm8 I v hv q hq => ?_⟩
    obtain ⟨hjet, hagree⟩ := hstep.2.2.2 m hm hm8 I v hv q hq
    exact ⟨hjet.trans (mul_le_mul_of_nonneg_right (hM _ (by omega)) (Real.exp_nonneg _)), hagree⟩
  obtain ⟨hA, _, _, hAP, hsum, hpred⟩ := hprec
  obtain ⟨_, _, _, _, hτ, _⟩ := ht
  have hV' : V ∈ chart (2 * D.tests.τ) :=
    fun e => (hV e).trans (by linarith)
  have hsmall : D.tests.τ * (16 + 128 * (K.B * K.S) + 128 * (K.B * K.S) ^ 2) ≤ 1 := by
    change D.tests.τ * Z ≤ 1
    have h := mul_le_mul_of_nonneg_right hτ0 hZ0.le
    rwa [inv_mul_cancel₀ hZ0.ne'] at h
  let G : Geo K d :=
    { g := g
      D := D
      V := V
      E := E
      legal := hg
      bump := hbump
      trunc := htr
      τ_pos := hτ
      τ_small := hsmall
      sum_one := hsum
      pred := hpred
      chartV := hV'
      frame := hE
      row_sum := hQ
      chart_q := hq }
  intro z m hm1 hm4 I hI v hv
  let P : Pt K d :=
    { G with
      z := z
      m := m
      I := I
      v := v
      unit := hv }
  have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  obtain ⟨⟨u, w⟩, hmax⟩ := Finite.exists_max fun q : Fin m × Fin m =>
    siteDist (blockLabel g (I q.1)) (blockLabel g (I q.2))
  have hdiam : Compact.diameter (blockLabel g ∘ I) ≤
      siteDist (blockLabel g (I u)) (blockLabel g (I w)) :=
    ciSup_le fun i => ciSup_le fun j => hmax (i, j)
  have h := hmain P hgL hm1 hm4 hI hb p hstep' hquad.2.2.2 hA hAP u w
  have he : conditionalJet (conditionalRemainder D V E) V z I v =
      P.Q.jet P.Rfun (a := P.m) fun i => i := by
    unfold conditionalJet JetData.jet
    change iteratedFDeriv ℝ m P.Rfun P.p₀ _ = iteratedFDeriv ℝ m P.Rfun P.p₀ _
    congr 1
    funext i
    change _ = P.dir i
    unfold Pt.dir
    rcases hi : I i with y | Y
    · have hP : P.I i = .inl y := hi
      rw [hP]
    · have hP : P.I i = .inr Y := hi
      rw [hP]
  rw [he, ← Real.norm_eq_abs]
  refine h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
    (mul_nonneg hC.le (pow_nonneg hτ.le _)))
  exact mul_le_mul_of_nonpos_left (Nat.cast_le.mpr hdiam)
    (neg_nonpos.mpr (show 0 ≤ r / 16 by positivity))

end SigmaModel
