module

public import SigmaModel.Proofs.Lift.OneSmooth.Geometry
public import SigmaModel.Proofs.Tools.Jet.Products
public import SigmaModel.Proofs.Lift.Chords.Cutoff

/-! LiftOneSmooth (L4020): smooth squared-chord cutoff and polynomial jets. -/

public section

namespace SigmaModel.LiftOneSmoothProof

open LiftOneProof LiftFlatScore Tools
open LocDerivative (JetBound)
open scoped RealInnerProductSpace

noncomputable section

variable {n L : ℕ} [NeZero L] (D : LiftStepData n L) (X : TorusChain) (i : ℕ)

abbrev Sites := X.Grp i ⊕ X.Grp (i + 1)
abbrev Chords := EdgeOf (X.Grp i) ⊕ EdgeOf (X.Grp (i + 1)) ⊕ X.Grp i

def tested (x : X.Grp i) : Chords X i → Prop :=
  let S := patch D X i x
  let T := X.liftBlockSites D.grid i S
  fun
  | .inl e => e.1 ∈ T ∧ (X.per i).tip e ∈ T
  | .inr (.inl e) => e.1 ∈ S ∧ (X.per (i + 1)).tip e ∈ S
  | .inr (.inr y) => y ∈ T

def chordSites : Chords X i → Sites X i × Sites X i
  | .inl e => (Sum.inl ((X.per i).tip e), Sum.inl e.1)
  | .inr (.inl e) => (Sum.inr ((X.per (i + 1)).tip e), Sum.inr e.1)
  | .inr (.inr y) => (Sum.inl y, Sum.inr ((X.per i).blockOf D.grid (X.per (i + 1)) y))

def chordScale : Chords X i → ℝ
  | .inr (.inl _) => D.nextStrength
  | _ => D.strength

def cutFactor (e : Chords X i) (u : Sites X i → Amb n) : ℝ :=
  let a := chordSites D X i e
  Bg.descendingCutoff (Real.log D.strength ^ 2) ((2 * Real.log D.strength) ^ 2)
    (chordScale D X i e * ‖u a.1 - u a.2‖ ^ 2)

open Classical in
def active (x : X.Grp i) : Finset (Chords X i) :=
  Finset.univ.filter (tested D X i x)

def ambientCutoff (x : X.Grp i) (u : Sites X i → Amb n) : ℝ :=
  ∏ e ∈ active D X i x, cutFactor D X i e u

omit [NeZero L] in
theorem cutoff_trace (hb : 0 ≤ D.strength) (hb' : 0 ≤ D.nextStrength)
    (x : X.Grp i) (q : Config (Sites X i) n) :
    ambientCutoff D X i x (Bg.ambientConfig q) =
      X.liftCutoff D.grid D.strength D.nextStrength i x (q ∘ Sum.inl) (q ∘ Sum.inr) := by
  classical
  unfold ambientCutoff active TorusChain.liftCutoff
  rw [Finset.prod_filter]
  apply Finset.prod_congr rfl
  intro e _
  have hzero : Bg.descendingCutoff (Real.log D.strength ^ 2)
      ((2 * Real.log D.strength) ^ 2) 0 = 1 := by
    unfold Bg.descendingCutoff
    rw [Real.smoothTransition.zero_of_nonpos]
    · norm_num
    · apply div_nonpos_of_nonpos_of_nonneg <;> nlinarith
  rcases e with e | e | y <;>
    simp only [tested, TorusChain.liftPatchChords, patch] <;> split_ifs with h <;>
    simp only [h, ite_true, ite_false, zero_pow (by decide : 2 ≠ 0),
      cutFactor, chordSites, chordScale, TorusChain.liftFineChord,
      TorusChain.liftParentChord, Periods.diff, Bg.ambientConfig, Function.comp_apply,
      mul_pow, Real.sq_sqrt hb, Real.sq_sqrt hb'] <;>
    simp [show Bg.descendingCutoff (Real.log D.strength ^ 2)
      (2 ^ 2 * Real.log D.strength ^ 2) 0 = 1 by simpa only [mul_pow] using hzero]

omit [NeZero L] in
theorem factor_smooth (e : Chords X i) : ContDiff ℝ (⊤ : ENat) (cutFactor D X i e) := by
  unfold cutFactor Bg.descendingCutoff
  have h : ContDiff ℝ (⊤ : ENat)
      (fun u : Sites X i → Amb n => ‖u (chordSites D X i e).1 -
        u (chordSites D X i e).2‖ ^ 2) :=
    ((contDiff_apply ℝ _ _).sub (contDiff_apply ℝ _ _)).norm_sq ℝ
  fun_prop

omit [NeZero L] in
theorem cutoff_smooth (x : X.Grp i) : ContDiff ℝ (⊤ : ENat) (ambientCutoff D X i x) := by
  unfold ambientCutoff
  exact contDiff_prod (fun e _ => factor_smooth D X i e)

private theorem active_card {Q : ℝ} (H : Geometry D X i Q) (x : X.Grp i) :
    ((active D X i x).card : ℝ) ≤ 2000 * (L : ℝ)^2 * D.strength := by
  classical
  let S := patch D X i x
  let T := X.liftBlockSites D.grid i S
  let U := (T ×ˢ (Finset.univ : Finset (Fin 2))).disjSum
    ((S ×ˢ (Finset.univ : Finset (Fin 2))).disjSum T)
  have hsub : active D X i x ⊆ U := by
    intro e he
    have he' := (Finset.mem_filter.mp he).2
    rcases e with e | e | y <;>
      simp [tested, U, S, T] at he' ⊢ <;> tauto
  have hcard := Finset.card_le_card hsub
  simp only [U, Finset.card_disjSum, Finset.card_product, Finset.card_univ,
    Fintype.card_fin] at hcard
  have h := (Nat.cast_le (α := ℝ)).mpr hcard
  push_cast at h
  exact h.trans (by dsimp [T, S] at h ⊢; linarith [H.patch_card x, H.blockSites_card x])

private theorem profile_jets (r : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ s : ℝ, 1 ≤ s → ∀ t : ℝ,
      LiftFlatScore.JetAt r (Bg.descendingCutoff (s^2) ((2*s)^2)) t C ∧
      |Bg.descendingCutoff (s^2) ((2*s)^2) t| ≤ 1 := by
  classical
  choose B hp hB using fun j => Bg.RescaledCutoff.proof j
  let C := 1 + ∑ j ∈ Finset.range (r+1), B j
  have hC : 1 ≤ C := by
    dsimp [C]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => (hp j).le)
  refine ⟨C, hC, fun s hs t => ?_⟩
  have hgap : 1 ≤ (2*s)^2 - s^2 := by nlinarith
  have ha : s^2 < (2*s)^2 := by linarith
  obtain ⟨hsm, hval, _, _, _⟩ := hB 0 _ _ ha
  refine ⟨⟨hsm.contDiffAt.of_le (by simp), fun j hj => ?_⟩, ?_⟩
  · rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
    have hder := (hB j _ _ ha).2.2.2.2 t
    have hsum : B j ≤ C := by
      dsimp [C]
      have hle := Finset.single_le_sum (f := B) (fun k _ => (hp k).le)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
      linarith
    exact hder.trans ((div_le_self (hp j).le (one_le_pow₀ hgap)).trans hsum)
  · exact (abs_of_nonneg (hval t).1).trans_le (hval t).2

/-- A squared chord profile has a relative jet with amplitude one and a polynomial
rate, independently of the ambient site count. -/
theorem factor_jets (r : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {I : Type} [Fintype I] {n : ℕ}
      (q : Config I n) (a b : I) (s β M : ℝ),
      1 ≤ s → 0 ≤ β → β ≤ M → 1 ≤ M →
      JetBound r (fun u : I → Amb n =>
        Bg.descendingCutoff (s^2) ((2*s)^2) (β * ‖u a - u b‖^2))
        (Bg.ambientConfig q) 1 (C * M^r) := by
  obtain ⟨P, hP, hprofile⟩ := profile_jets r
  let C := r.factorial * P * (2^r * 4)^r
  have hC : 1 ≤ C := by
    dsimp [C]
    have hf : (1 : ℝ) ≤ r.factorial := by exact_mod_cast Nat.factorial_pos r
    have htwo : 1 ≤ (2:ℝ)^r * 4 := by linarith [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := r)]
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hf hP)
      (one_le_pow₀ htwo)
  refine ⟨C, hC, ?_⟩
  intro I _ n q a b s β M hs hβ hBM hM
  let p := Bg.ambientConfig q
  have hp : ‖p‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    (fun j => by simp [p, Bg.ambientConfig])
  let L : (I → Amb n) →L[ℝ] Amb n :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I => Amb n) a -
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I => Amb n) b
  have hL : ‖L‖ ≤ 2 := ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun u => by
    change ‖u a - u b‖ ≤ _
    linarith [norm_sub_le (u a) (u b), norm_le_pi_norm u a, norm_le_pi_norm u b]
  have hlin : LiftFlatScore.JetAt r L p 2 :=
    (LiftFlatScore.JetAt.linear L p).mono (by rw [max_eq_left hp, mul_one]; exact hL)
  have hsq := (hlin.inner hlin).smul β
  have hsq' : LiftFlatScore.JetAt r (fun u : I → Amb n => β * ‖u a - u b‖^2) p (M * (2^r * 4)) := by
    have hconst : 0 ≤ (2:ℝ)^r * 4 := by positivity
    have hh := hsq.mono (show ‖β‖ * (2^r * 2 * 2) ≤ M * (2^r * 4) by
      rw [Real.norm_of_nonneg hβ]
      nlinarith [mul_le_mul_of_nonneg_right hBM hconst])
    simpa only [L, sub_apply, ContinuousLinearMap.proj_apply,
      real_inner_self_eq_norm_sq, smul_eq_mul] using hh
  obtain ⟨hpr, hval⟩ := hprofile s hs (β * ‖p a - p b‖^2)
  have hj := hsq'.comp hpr
  have hA : 1 ≤ M * (2^r * 4) := by
    apply one_le_mul_of_one_le_of_one_le hM
    linarith [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := r)]
  rw [max_eq_right hA] at hj
  have hj' : LiftFlatScore.JetAt r (fun u : I → Amb n =>
      Bg.descendingCutoff (s^2) ((2*s)^2) (β * ‖u a - u b‖^2)) p (C * M^r) := by
    refine hj.mono ?_
    dsimp [C]
    rw [mul_pow]
    ring_nf
    exact le_rfl
  intro j hjr
  cases j with
  | zero => simpa only [pow_zero, mul_one, norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hval
  | succ j =>
    refine (hj'.norm_le _ hjr).trans ?_
    rw [one_mul]
    exact le_self_pow₀ (one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ hM)) (by omega)

theorem cutoff_jets (r : ℕ) (Q : ℝ) (hQ : 1 ≤ Q) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {n L : ℕ} [NeZero L] {D : LiftStepData n L}
      {X : TorusChain} {i : ℕ} (_H : Geometry D X i Q),
      D.nextStrength ≤ Q * D.strength →
      ∀ x (q : Config (Sites X i) n),
      LiftFlatScore.JetAt r (ambientCutoff D X i x) (Bg.ambientConfig q)
        ((2000 * (L : ℝ)^2 * C * Q^r)^r * D.strength^(r*(r+1))) := by
  obtain ⟨C, hC, hfactor⟩ := factor_jets r
  refine ⟨C, hC, ?_⟩
  intro n L _ D X i H hb' x q
  have hb : 1 ≤ D.strength := by
    rw [← Real.exp_log H.positive]; exact Real.one_le_exp (by linarith [H.log])
  have hM : 1 ≤ Q * D.strength := one_le_mul_of_one_le_of_one_le hQ hb
  let R := C * (Q * D.strength)^r
  have hR : 0 ≤ R := by positivity [hC]
  have hfac (e : Chords X i) : JetBound r (cutFactor D X i e) (Bg.ambientConfig q) 1 R := by
    have hβ : 0 ≤ chordScale D X i e := by
      rcases e with e | e | y <;> first | exact H.positive.le | exact H.next_positive.le
    have hβ' : chordScale D X i e ≤ Q * D.strength := by
      rcases e with e | e | y <;>
        first | exact hb' | exact le_mul_of_one_le_left H.positive.le hQ
    exact hfactor q _ _ _ _ _ H.log_one hβ hβ' hM
  obtain ⟨hs, hj⟩ := jetBound_finset_prod_at (active D X i x)
    (fun e _ => (factor_smooth D X i e).contDiffAt.of_le (by simp))
    (fun _ _ => hR) (fun e _ => hfac e)
  simp only [Finset.prod_const, one_pow, Finset.sum_const, nsmul_eq_mul] at hj
  refine ⟨hs, fun j hjr => (hj j hjr).trans ?_⟩
  rw [one_mul]
  have hcard := active_card D X i H x
  have hbase : ((active D X i x).card : ℝ) * R ≤
      2000 * (L : ℝ)^2 * C * Q^r * D.strength^(r+1) := by
    calc
      _ ≤ (2000 * (L : ℝ)^2 * D.strength) * R := mul_le_mul_of_nonneg_right hcard hR
      _ = _ := by dsimp [R]; rw [mul_pow, pow_succ]; ring
  have hL : (1:ℝ) ≤ L := H.walkPatch.side
  have hbase1 : 1 ≤ 2000 * (L : ℝ)^2 * C * Q^r * D.strength^(r+1) := by
    have h1 := one_le_pow₀ hL (n := 2)
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (by linarith) hC) (one_le_pow₀ hQ))
      (one_le_pow₀ hb)
  calc
    _ ≤ (2000 * (L : ℝ)^2 * C * Q^r * D.strength^(r+1))^j :=
      pow_le_pow_left₀ (by positivity) hbase _
    _ ≤ (2000 * (L : ℝ)^2 * C * Q^r * D.strength^(r+1))^r :=
      pow_le_pow_right₀ hbase1 hjr
    _ = _ := by rw [mul_pow, ← pow_mul, mul_comm (r+1) r]

end

end SigmaModel.LiftOneSmoothProof

