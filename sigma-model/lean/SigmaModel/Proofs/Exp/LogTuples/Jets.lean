module

public import SigmaModel.Statements.Exp.Log
public import SigmaModel.Proofs.Obs.Jets.InverseJet
public import SigmaModel.Proofs.Bg.Gauss.Jets.Products

/-!
# Rotation jet estimates for LogTupleBounds (L1729–L1739, L7064)
-/

public section

namespace SigmaModel.ExpLogTuples

open Finset Bg ObsJets
open scoped Classical

variable {𝕜 G : Type} [RCLike 𝕜] [AddCommGroup G] {n : ℕ}

theorem mixed_le {T : Periods G} {r : ℕ} {u : ℝ} {o : G} {E : Finset (EdgeOf G)}
    {f : Config G n → 𝕜} {N : ℝ} (h : T.JetLe r u o E f N) (hu : 0 < u)
    (V : Config G n) (hV : ∀ e ∈ E, ‖T.diff V e‖ < 4 * u) :
    ∀ j ≤ r, ∀ A : Fin j → G → Skew n,
      (∀ i x v, ‖Matrix.toEuclideanLin (A i x : Matrix (Fin n) (Fin n) ℝ) v‖ ≤
        u * (1 + (T.graphDist x o : ℝ)) ^ 8 * ‖v‖) →
      ‖iteratedFDeriv ℝ j (fun z => f (rotateSpins A z V))
        0 (fun i => Pi.single i 1)‖ ≤ N := by
  obtain ⟨b, hb, hj⟩ := h
  have hn (k : ℕ) (hk : k ∈ range (r + 1)) : 0 ≤ b k := by
    apply (norm_nonneg _).trans (hj k (by simpa using hk) V hV 0 ?_)
    intro i x v
    simp only [Pi.zero_apply, ZeroMemClass.coe_zero, map_zero, LinearMap.zero_apply, norm_zero]
    positivity
  intro j hjr A hA
  exact (hj j hjr V hV A hA).trans
    ((single_le_sum hn (mem_range.mpr (by omega))).trans hb)

private noncomputable def directions {d k : ℕ} (w : Fin k → Fin d → ℝ) :
    (Fin k → ℝ) →L[ℝ] (Fin d → ℝ) :=
  ∑ i, (ContinuousLinearMap.proj i).smulRight (w i)

private theorem directions_apply {d k : ℕ} (w : Fin k → Fin d → ℝ) (z : Fin k → ℝ) :
    directions w z = ∑ i, z i • w i := by simp [directions]

private theorem directions_single {d k : ℕ} (w : Fin k → Fin d → ℝ) (i : Fin k) :
    directions w (Pi.single i 1) = w i := by simp [directions_apply]

omit [AddCommGroup G] in
private theorem rotate_directions {d k : ℕ} (A : Fin d → G → Skew n)
    (w : Fin k → Fin d → ℝ) (z : Fin k → ℝ) (V : Config G n) :
    rotateSpins A (directions w z) V =
      rotateSpins (fun i x => ∑ l, w i l • A l x) z V := by
  funext x
  unfold rotateSpins
  congr 1
  simp only [directions_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    sum_smul, smul_sum, mul_smul]
  rw [sum_comm]

omit [AddCommGroup G] in
private theorem combined_bound {d k : ℕ} (A : Fin d → G → Skew n)
    (w : Fin k → Fin d → ℝ) (hw : ∀ i, ‖w i‖ ≤ 1) (W : G → ℝ)
    (hW : ∀ x, 0 ≤ W x)
    (hA : ∀ i x v, ‖Matrix.toEuclideanLin (A i x : Matrix (Fin n) (Fin n) ℝ) v‖ ≤
      W x / (d + 1) * ‖v‖) :
    ∀ i x v, ‖Matrix.toEuclideanLin
      (↑(∑ l, w i l • A l x) : Matrix (Fin n) (Fin n) ℝ) v‖ ≤ W x * ‖v‖ := by
  intro i x v
  simp only [Submodule.coe_sum, Submodule.coe_smul, map_sum, map_smul,
    LinearMap.sum_apply, LinearMap.smul_apply]
  calc
    _ ≤ ∑ l, ‖w i l • Matrix.toEuclideanLin (A l x : Matrix (Fin n) (Fin n) ℝ) v‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _l : Fin d, W x / (d + 1) * ‖v‖ := by
      apply sum_le_sum
      intro l _
      rw [norm_smul]
      exact (mul_le_of_le_one_left (norm_nonneg _)
        ((norm_le_pi_norm (w i) l).trans (hw i))).trans (hA l x v)
    _ ≤ _ := by
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      have h : (d : ℝ) * (W x / (d + 1)) ≤ W x := by
        rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
        nlinarith [hW x]
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_right h (norm_nonneg v)

theorem chart_jet_le {T : Periods G} {r d : ℕ} {u : ℝ} {o : G} {E : Finset (EdgeOf G)}
    {f : Config G n → 𝕜} {N : ℝ} (h : T.JetLe r u o E f N) (hu : 0 < u)
    (V : Config G n) (hV : ∀ e ∈ E, ‖T.diff V e‖ < 4 * u)
    (A : Fin d → G → Skew n)
    (hf : ContDiffAt ℝ r (fun z => f (rotateSpins A z V)) 0)
    (hA : ∀ i x v, ‖Matrix.toEuclideanLin (A i x : Matrix (Fin n) (Fin n) ℝ) v‖ ≤
      (u * (1 + (T.graphDist x o : ℝ)) ^ 8) / (d + 1) * ‖v‖) :
    jetNorm r (fun z => f (rotateSpins A z V)) 0 ≤ ((r + 1 : ℕ) : ℝ) * N := by
  apply jet_le_of_derivatives
  intro k hk
  have hN : 0 ≤ N := (norm_nonneg _).trans (mixed_le h hu V hV 0 (Nat.zero_le _) 0 (by
    intro i
    exact i.elim0))
  apply multilinear_norm_le hN
  intro w hw
  let F := fun z : Fin d → ℝ => f (rotateSpins A z V)
  have hs := iterated_linear_precomp (directions w) (f := F) (j := k) (x := 0)
    (by simpa only [map_zero] using hf.of_le (show (k : WithTop ℕ∞) ≤ r by exact_mod_cast hk))
  have he := DFunLike.congr_fun hs (fun i => Pi.single i (1 : ℝ))
  simp only [map_zero, ContinuousMultilinearMap.compContinuousLinearMap_apply,
    directions_single] at he
  rw [← he]
  have heq : F ∘ directions w = fun z => f (rotateSpins (fun i x => ∑ l, w i l • A l x) z V) :=
    funext fun z => congrArg f (rotate_directions A w z V)
  rw [heq]
  exact mixed_le h hu V hV k hk _ (combined_bound A w hw _ (fun x => by positivity) hA)

omit [AddCommGroup G] in
theorem rotate_zero {d : ℕ} (A : Fin d → G → Skew n) (V : Config G n) :
    rotateSpins A 0 V = V := by
  funext x
  apply Subtype.ext
  simp [rotateSpins, skewRot]

omit [AddCommGroup G] in
theorem rotate_scale {d : ℕ} (A : Fin d → G → Skew n) (K : ℝ)
    (z : Fin d → ℝ) (V : Config G n) :
    rotateSpins (fun i x => K • A i x) z V = rotateSpins A (K • z) V := by
  funext x
  unfold rotateSpins
  congr 1
  apply sum_congr rfl
  intro i _
  simp [smul_smul, mul_comm]

omit [AddCommGroup G] [RCLike 𝕜] in
theorem chart_restrict {d : ℕ} (A : Fin d → G → Skew n) (V : Config G n)
    (P : Finset G) (f : Config G n → 𝕜) (hf : DependsOn f (P : Set G)) :
    (fun z => f (rotateSpins (fun i x => if x ∈ P then A i x else 0) z V)) =
      fun z => f (rotateSpins A z V) := by
  funext z
  apply hf
  intro x hx
  have hx' : x ∈ P := hx
  simp [rotateSpins, hx']

theorem jetNorm_prod_le {D I : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    (r : ℕ) (x : D) (Y : Finset I) (f : I → D → 𝕜)
    (hf : ∀ i ∈ Y, ContDiffAt ℝ r (f i) x) :
    jetNorm r (fun z => ∏ i ∈ Y, f i z) x ≤ ∏ i ∈ Y, jetNorm r (f i) x := by
  induction Y using Finset.induction_on with
  | empty =>
    simp only [prod_empty]
    unfold jetNorm jetNormOver
    rw [sum_eq_single 0]
    · simp
    · intro j _ hj
      rw [iteratedFDeriv_const_of_ne hj]
      simp
    · simp
  | @insert i Y hi ih =>
    have hfi := hf i (mem_insert_self _ _)
    have hfY := fun j hj => hf j (mem_insert_of_mem hj)
    have hprod : ContDiffAt ℝ r (fun z => ∏ j ∈ Y, f j z) x :=
      contDiffAt_prod hfY
    simp only [prod_insert hi]
    exact (JetNormMul.proof r (f i) _ x hfi hprod).trans
      (mul_le_mul_of_nonneg_left (ih hfY) (JetNormNonneg.proof _ _ _))

theorem mixed_le_scaled {d r : ℕ} (f : (Fin d → ℝ) → 𝕜) (K : ℝ)
    (hK : 1 ≤ K) (hd : d ≤ r) (hf : ContDiffAt ℝ r f 0) :
    ‖iteratedFDeriv ℝ d (fun z => f (K • z)) 0 (fun i => Pi.single i 1)‖ ≤
      K ^ r * (r.factorial * jetNorm r f 0) := by
  rw [iterated_smul_precomp K (hf.of_le (by exact_mod_cast hd)), norm_smul,
    Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (by linarith) _)]
  have he : ‖iteratedFDeriv ℝ d f 0 (fun i => Pi.single i 1)‖ ≤
      ‖iteratedFDeriv ℝ d f 0‖ := by
    simpa [Pi.norm_single] using
      (iteratedFDeriv ℝ d f 0).le_opNorm (fun i => Pi.single i (1 : ℝ))
  have hjet := norm_iterated_le_jet hd f 0
  have hfac : (d.factorial : ℝ) ≤ r.factorial := by
    exact_mod_cast Nat.factorial_le hd
  exact mul_le_mul (pow_le_pow_right₀ hK hd)
    (he.trans (hjet.trans (mul_le_mul_of_nonneg_right hfac (JetNormNonneg.proof _ _ _))))
    (norm_nonneg _) (by positivity)

end SigmaModel.ExpLogTuples

