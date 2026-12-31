module

public import SigmaModel.Proofs.Exp.SquareNormal.Jets
public import SigmaModel.Proofs.Bg.Gauss.Charts.LocalBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! # Local chart Jacobian (L1592–L1596).
The inner product differs from one by a quadratic relative-spin jet.
The coordinate reindexing argument is adapted from the project's
`SigmaModel/Proofs/Exp/SquareNormal/Contraction.lean`.
-/

public section

namespace SigmaModel.ExpLocalTerms

open Set Filter SquareNormal
open scoped Matrix Topology

private theorem rotation_reindex {n m j : ℕ} {G : Type} (A : Fin m → G → Skew n)
    (a : Fin j → Fin m) (V : Config G n) (z : Fin j → ℝ) :
    rotateSpins A (∑ i, z i • Pi.single (a i) (1 : ℝ)) V =
      rotateSpins (fun i => A (a i)) z V := by
  classical
  unfold rotateSpins
  funext x
  congr 1
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  simp [Pi.single_apply, ite_smul]

private theorem mixed_reindex {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {G : Type} {n r m j : ℕ} {u B : ℝ} {f : Config G n → W} {V : Config G n}
    (hf : JetAt r u f V B) (hj : j ≤ r) (A : Fin m → G → Skew n)
    (hA : ∀ i x v, ‖Matrix.toEuclideanLin (A i x : Matrix (Fin n) (Fin n) ℝ) v‖ ≤
      u * ‖v‖) (a : Fin j → Fin m) :
    ‖iteratedFDeriv ℝ j (fun z : Fin m → ℝ => f (rotateSpins A z V)) 0
      (fun i => Pi.single (a i) 1)‖ ≤ B := by
  classical
  let L : (Fin j → ℝ) →L[ℝ] (Fin m → ℝ) :=
    ∑ i, (ContinuousLinearMap.proj i).smulRight (Pi.single (a i) (1 : ℝ))
  let F := fun z : Fin m → ℝ => f (rotateSpins A z V)
  have hcomp : F ∘ L = fun z => f (rotateSpins (fun i => A (a i)) z V) := by
    funext z
    exact congrArg f (by simpa [L, sum_apply] using (rotation_reindex A a V z))
  have hL (i : Fin j) : L (Pi.single i 1) = Pi.single (a i) 1 := by
    simp [L, sum_apply, Pi.single_apply, ite_smul]
  have hF := hf.1 m A
  obtain ⟨s, hs, hfs⟩ := hF.contDiffOn (m := (j : WithTop ℕ∞))
    (by exact_mod_cast hj) (by simp)
  obtain ⟨t, ht, hto, h0t⟩ := mem_nhds_iff.1 hs
  have hpre := hto.preimage L.continuous
  have h0 : (0 : Fin j → ℝ) ∈ L ⁻¹' t := by simpa using h0t
  have hder : iteratedFDeriv ℝ j (F ∘ L) 0 =
      (iteratedFDeriv ℝ j F 0).compContinuousLinearMap (fun _ => L) := by
    rw [← iteratedFDerivWithin_of_isOpen j hpre h0,
      L.iteratedFDerivWithin_comp_right (hfs.mono ht) hto.uniqueDiffOn
        hpre.uniqueDiffOn h0 le_rfl, map_zero,
      iteratedFDerivWithin_of_isOpen j hto h0t]
  have h := hf.2 j hj (fun i => A (a i)) (fun i => hA (a i))
  rw [← hcomp, hder, ContinuousMultilinearMap.compContinuousLinearMap_apply] at h
  simpa only [hL] using h

private theorem rotation_operator_bound {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {G : Type} {n r m j : ℕ} {u B : ℝ} {f : Config G n → W} {V : Config G n}
    (hf : JetAt r u f V B) (hB : 0 ≤ B) (hj : j ≤ r) (hm : m ≤ r)
    (A : Fin m → G → Skew n)
    (hA : ∀ i x v, ‖Matrix.toEuclideanLin (A i x : Matrix (Fin n) (Fin n) ℝ) v‖ ≤
      u * ‖v‖) :
    ‖iteratedFDeriv ℝ j (fun z : Fin m → ℝ => f (rotateSpins A z V)) 0‖ ≤
      ((r : ℝ) + 1) ^ r * B := by
  classical
  let T := iteratedFDeriv ℝ j (fun z : Fin m → ℝ => f (rotateSpins A z V)) 0
  have hpow : (m : ℝ) ^ j ≤ ((r : ℝ) + 1) ^ r := by
    calc
      _ ≤ ((r : ℝ) + 1) ^ j := by gcongr; exact_mod_cast (by omega : m ≤ r + 1)
      _ ≤ _ := pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) r]) hj
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) (fun v => ?_)
  change ‖T v‖ ≤ _
  have hv : v = fun i => ∑ k : Fin m, v i k • Pi.single k (1 : ℝ) := by
    funext i k
    simp [Pi.single_apply]
  conv_lhs => rw [hv]
  rw [T.map_sum_finset]
  simp only [Fintype.piFinset_univ]
  calc
    _ ≤ ∑ a : Fin j → Fin m, ‖T (fun i => v i (a i) • Pi.single (a i) 1)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _a : Fin j → Fin m, B * ∏ i, ‖v i‖ := by
      apply Finset.sum_le_sum
      intro a ha
      rw [T.map_smul_univ, norm_smul, norm_prod, mul_comm B]
      apply mul_le_mul
      · gcongr with i
        exact norm_le_pi_norm (v i) (a i)
      · exact mixed_reindex hf hj A hA a
      · exact norm_nonneg _
      · positivity
    _ = (m : ℝ) ^ j * B * ∏ i, ‖v i‖ := by
      simp [mul_assoc]
    _ ≤ _ := by gcongr

theorem jet_value {G W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {n r : ℕ} {u B : ℝ} {f : Config G n → W} {V : Config G n}
    (h : JetAt r u f V B) : ‖f V‖ ≤ B := by
  have h' := h.2 0 (Nat.zero_le _) (fun j => Fin.elim0 j) (fun j => Fin.elim0 j)
  rw [iteratedFDeriv_zero_apply] at h'
  have he : rotateSpins (fun j : Fin 0 => Fin.elim0 j) (0 : Fin 0 → ℝ) V = V := by
    funext x
    apply Subtype.ext
    simp [ObsJets.rotateSpins_ambient]
  have hz : (![] : Fin 0 → ℝ) = 0 := Subsingleton.elim _ _
  simpa only [hz, he] using h'

private theorem log_derivative_bound : ∃ C : ℝ, 1 ≤ C ∧
    ∀ j ≤ 8, ∀ x ∈ Icc (1 / 2 : ℝ) 2, ‖iteratedFDeriv ℝ j Real.log x‖ ≤ C := by
  have hs : IsOpen ({0}ᶜ : Set ℝ) := isClosed_singleton.isOpen_compl
  have hb (j : ℕ) : ∃ C : ℝ, ∀ x ∈ Icc (1 / 2 : ℝ) 2,
      ‖iteratedFDeriv ℝ j Real.log x‖ ≤ C := by
    have hcont := (Real.contDiffOn_log (n := (j : WithTop ℕ∞))).continuousOn_iteratedFDerivWithin
      (m := j) le_rfl hs.uniqueDiffOn
    have hsub : Icc (1 / 2 : ℝ) 2 ⊆ {0}ᶜ := by
      intro x hx
      simp only [mem_compl_iff, mem_singleton_iff]
      linarith [hx.1]
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (hcont.mono hsub)
    refine ⟨C, fun x hx => ?_⟩
    rw [← iteratedFDerivWithin_of_isOpen j hs (hsub hx)]
    exact hC x hx
  choose C hC using hb
  refine ⟨1 + ∑ j ∈ Finset.range 9, max 0 (C j),
    le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => le_max_left _ _), ?_⟩
  intro j hj x hx
  exact (hC j x hx).trans ((le_max_right _ _).trans
    ((Finset.single_le_sum (fun i _ => le_max_left (0 : ℝ) (C i))
      (Finset.mem_range.mpr (by omega : j < 9))).trans (by linarith)))

private theorem log_value (x B : ℝ) (hB : 0 ≤ B) (hB' : B ≤ 1 / 2)
    (hx : |x - 1| ≤ B) : |Real.log x| ≤ 2 * B := by
  have hx' := abs_le.mp hx
  have hp : 0 < x := by linarith
  rw [abs_le]
  constructor
  · have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
    rw [Real.log_inv] at h
    have hdiv : (1 : ℝ) / x ≤ 1 + 2 * B := by
      apply (div_le_iff₀ hp).mpr
      nlinarith [mul_nonneg hB (show 0 ≤ x - 1/2 by linarith)]
    have hinv : x⁻¹ - 1 ≤ 2 * B := by
      rw [one_div] at hdiv
      linarith
    linarith
  · linarith [Real.log_le_sub_one_of_pos hp]

theorem log_near_one_jet :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (G : Type) (n : ℕ) (V : Config G n) (f : Config G n → ℝ) (u b : ℝ),
      0 < b → 9 ^ 8 * b ≤ 1 / 2 → JetAt 8 u (fun v => f v - 1) V b →
      JetAt 8 u (fun v => Real.log (f v)) V (C * b) := by
  obtain ⟨C, hC, hCb⟩ := log_derivative_bound
  refine ⟨(Nat.factorial 8 : ℝ) * (C + 2) * 9 ^ 8, by norm_num; linarith, ?_⟩
  intro G n V f u b hb hb' hf
  let a := f V
  let B : ℝ := 9 ^ 8 * b
  have hb₁ : b ≤ B := by dsimp [B]; nlinarith
  have hB : 0 < B := by dsimp [B]; positivity
  have hav : |a - 1| ≤ b := by simpa [a, Real.norm_eq_abs] using jet_value hf
  have ha : a ∈ Icc (1 / 2 : ℝ) 2 := by
    have hh := abs_le.mp hav
    constructor <;> linarith
  have ha' : a ≠ 0 := by linarith [ha.1]
  have hzero (m : ℕ) (A : Fin m → G → Skew n) : rotateSpins A 0 V = V := by
    funext x
    apply Subtype.ext
    rw [ObsJets.rotateSpins_ambient]
    have he : (∑ j : Fin m, (0 : Fin m → ℝ) j • ObsJets.matrixEnd n (A j x)) = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      change (0 : ℝ) • ObsJets.matrixEnd n (A j x) = 0
      exact zero_smul ℝ (ObsJets.matrixEnd n (A j x))
    rw [he, NormedSpace.exp_zero]
    rfl
  have hsm (m : ℕ) (A : Fin m → G → Skew n) :
      ContDiffAt ℝ 8 (fun z => f (rotateSpins A z V)) 0 := by
    have h := (hf.1 m A).add (contDiffAt_const (c := (1 : ℝ)))
    simpa using h
  refine ⟨fun m A => (Real.contDiffAt_log.mpr (by rw [hzero]; exact ha')).comp 0 (hsm m A), ?_⟩
  intro m hm A hA
  let F := fun z : Fin m → ℝ => f (rotateSpins A z V)
  let H := fun z : Fin m → ℝ => B⁻¹ • (F z - a)
  let L : ℝ →L[ℝ] ℝ := B • ContinuousLinearMap.id ℝ ℝ
  let J := fun y : ℝ => Real.log (y + a)
  let logF := J ∘ L
  have hF : ContDiffAt ℝ m F 0 := (hsm m A).of_le (by exact_mod_cast hm)
  have hH : ContDiffAt ℝ m H 0 := (hF.sub contDiffAt_const).const_smul _
  have hH0 : H 0 = 0 := by simp [H, F, hzero, a]
  have hlog : ContDiffAt ℝ m J 0 := by
    apply (Real.contDiffAt_log.mpr ?_).comp 0 (contDiffAt_id.add contDiffAt_const)
    simpa using ha'
  have hlogF : ContDiffAt ℝ m logF (H 0) := by
    rw [hH0]
    have hlog' : ContDiffAt ℝ m J (L 0) := by simpa only [map_zero] using hlog
    exact hlog'.comp 0 L.contDiff.contDiffAt
  have hL : ‖L‖ ≤ B := by simp [L, norm_smul, abs_of_pos hB]
  have hder (i : ℕ) (hi : i ≤ m) :
      ‖iteratedFDeriv ℝ i logF (H 0)‖ ≤ (C + 2) * B := by
    rw [hH0]
    by_cases hi₀ : i = 0
    · subst i
      rw [norm_iteratedFDeriv_zero]
      have hh := log_value a b hb.le (hb₁.trans hb') hav
      calc
        _ = |Real.log a| := by simp [logF, J, Real.norm_eq_abs]
        _ ≤ 2 * b := hh
        _ ≤ _ := by nlinarith
    · have hJ : ContDiffAt ℝ i J 0 := hlog.of_le (by exact_mod_cast hi)
      have hJ0 : ContDiffAt ℝ i J (L 0) := by simpa only [map_zero] using hJ
      have h := Bg.ChartEstimates.normLinearCompAt L hJ0
      rw [map_zero] at h
      have hJ' : ‖iteratedFDeriv ℝ i J 0‖ ≤ C := by
        dsimp [J]
        rw [iteratedFDeriv_comp_add_right]
        simpa using hCb i (hi.trans hm) a ha
      refine h.trans ((mul_le_mul hJ' (pow_le_pow_left₀ (norm_nonneg _) hL _) (by positivity)
        (zero_le_one.trans hC)).trans ?_)
      have hh : B ^ i ≤ B := by
        simpa only [pow_one] using pow_le_pow_of_le_one hB.le (by linarith : B ≤ 1)
          (show 1 ≤ i by omega)
      nlinarith [mul_le_mul_of_nonneg_left hh (show 0 ≤ C by linarith)]
  have hinput (i : ℕ) (hi : 1 ≤ i) (him : i ≤ m) :
      ‖iteratedFDeriv ℝ i H 0‖ ≤ (1 : ℝ) ^ i := by
    have h := rotation_operator_bound hf hb.le (him.trans hm) hm A hA
    have he : iteratedFDeriv ℝ i (fun z : Fin m → ℝ => F z - a) 0 =
        iteratedFDeriv ℝ i (fun z : Fin m → ℝ => F z - 1) 0 := by
      rw [Bg.ChartEstimates.derivativeSubConstant (by omega) (hF.of_le (by exact_mod_cast him)),
        Bg.ChartEstimates.derivativeSubConstant (by omega) (hF.of_le (by exact_mod_cast him))]
    change ‖iteratedFDeriv ℝ i (fun z : Fin m → ℝ => B⁻¹ • (F z - a)) 0‖ ≤ _
    rw [iteratedFDeriv_const_smul_apply' ((hF.of_le (by exact_mod_cast him)).sub
      contDiffAt_const), norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hB), he, one_pow]
    exact (mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hB.le)).trans (by
      have hh : ((8 : ℝ) + 1) ^ 8 * b = B := by dsimp [B]; norm_num
      rw [Nat.cast_ofNat, hh, inv_mul_cancel₀ hB.ne'])
  have he : logF ∘ H = fun z => Real.log (F z) := by
    funext z
    simp only [logF, J, Function.comp_apply, L, smul_apply,
      ContinuousLinearMap.id_apply, smul_eq_mul, H]
    congr 1
    field_simp
    ring
  have h := Bg.ChartEstimates.normCompAt hH hlogF hder hinput
  rw [he, one_pow, mul_one] at h
  have hprod : (∏ j : Fin m, ‖(Pi.single j (1 : ℝ) : Fin m → ℝ)‖) ≤ 1 := by
    simp [Pi.norm_single]
  refine ((ContinuousMultilinearMap.le_opNorm _ _).trans
    (mul_le_of_le_one_right (norm_nonneg _) hprod)).trans (h.trans ?_)
  have hfac : (m.factorial : ℝ) ≤ (Nat.factorial 8 : ℝ) := by exact_mod_cast Nat.factorial_le hm
  dsimp [B]
  nlinarith [mul_nonneg (sub_nonneg.mpr hfac) (show 0 ≤ (C+2) * 9^8 * b by positivity)]

end SigmaModel.ExpLocalTerms
