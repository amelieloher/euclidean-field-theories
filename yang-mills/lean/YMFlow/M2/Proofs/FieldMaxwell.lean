module

public import YMFlow.M2.Statements.OneLoop
public import YMFlow.M2.Proofs.FieldMaxwell.Pairs
public import YMFlow.M2.Proofs.FieldMaxwell.Symbol
public import YMFlow.M2.Proofs.FieldMaxwell.Taylor
import YMFlow.Lib.Torus.Torus01

/-!
# l.fieldmaxwell (Lemma 11.1): Maxwell coefficients in the field

`2[t²]𝔣(U^{(t)}) = Σ_{y,y'} y_1 y'_1 𝔣_2((y,2),(y',2))[X,X] =: S`. With
`κ(z) = K_𝔣((0,2),(z,2))[X,X] = Σ_y 𝔣_2((y,2),(z+y,2))[X,X]` (`kappa_eq`):
* the symbol bound gives `Σ_z κ(z) z_1² = -2π` (`kappa_bound`, `second_moment`);
* the flux identities (`flux_left`, `flux_right`, from `𝔣_2(∇φ, A) = 0`) give
  `Σ_z κ(z) z_1² = Σ_{y,y'} Fv(y,y')(y'_1 - y_1)² = -2S`.
Hence `S = π`. The paper's plane waves `A^{k_1}` are replaced by these moments of `κ`.
-/

public section

noncomputable section

namespace YMFlow.M2.Proofs.FieldMaxwell

open YMFlow

variable {N : ℕ}

/-- `2[t²]𝔣(U^{(t)}) = Σ_{y,y'} y_1 y'_1 𝔣_2((y,2),(y',2))[X,X]`. -/
private theorem two_densityCoeff (f : (l : ℕ) → Form N l) (X : Lie N) :
    2 * densityCoeff X f 2 =
      ∑' p : Pt ℤ × Pt ℤ, ((p.1 0 : ℤ) : ℝ) * ((p.2 0 : ℤ) : ℝ) * Fv f X p := by
  have hsupp : Function.support (fun es : Fin 2 → Link ℤ => f 2 es (fun i => magA1 X (es i))) ⊆
      Set.range g2 := by
    intro es hes
    rw [Function.mem_support] at hes
    have h0 : (es 0).2 = 1 := by
      by_contra h
      exact hes ((f 2 es).map_coord_zero 0 (by simp [magA1, h]))
    have h1 : (es 1).2 = 1 := by
      by_contra h
      exact hes ((f 2 es).map_coord_zero 1 (by simp [magA1, h]))
    refine ⟨((es 0).1, (es 1).1), ?_⟩
    funext i
    fin_cases i
    · exact Prod.ext rfl h0.symm
    · exact Prod.ext rfl h1.symm
  unfold densityCoeff
  rw [if_neg (by norm_num), ← g2_inj.tsum_eq hsupp]
  have hfac : ((Nat.factorial 2 : ℕ) : ℝ) = 2 := by norm_num [Nat.factorial]
  rw [hfac, ← mul_assoc, mul_inv_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_mul]
  refine tsum_congr fun p => ?_
  have e : (fun i => magA1 X (g2 p i)) =
      fun i => (![((p.1 0 : ℤ) : ℝ), ((p.2 0 : ℤ) : ℝ)] i) • (![X, X] i) := by
    funext i
    fin_cases i <;> simp [magA1, g2]
  rw [e, ContinuousMultilinearMap.map_smul_univ, Fin.prod_univ_two]
  simp [Fv]

private theorem sq_le_bse (p : Pt ℤ × Pt ℤ) {a : ℝ} (ha : |a| ≤ bse p) : |a| ^ 2 ≤ bse p ^ 2 :=
  pow_le_pow_left₀ (abs_nonneg a) ha 2

private theorem abs_diff_le (p : Pt ℤ × Pt ℤ) :
    |((p.2 0 : ℤ) : ℝ) - ((p.1 0 : ℤ) : ℝ)| ≤ 2 * bse p := by
  have h1 := abs_fst_le_bse p
  have h2 := abs_snd_le_bse p
  calc _ ≤ |((p.2 0 : ℤ) : ℝ)| + |((p.1 0 : ℤ) : ℝ)| := abs_sub _ _
    _ ≤ _ := by linarith

/-- **The first claim**: `2[t²]𝔣(U^{(t)}) = π`. -/
private theorem first_claim (X : Lie N) (hX : ‖X‖ = 1) (f : (l : ℕ) → Form N l) (hf : IsDensity f)
    (hgrad : ∀ (φ : Pt ℤ →₀ Lie N) (A : Link ℤ →₀ Lie N), (f 2).evalFin ![gradFin φ, A] = 0)
    (π : ℝ) (hπ : (densityForm f).HasMaxwellFull π) : 2 * densityCoeff X f 2 = π := by
  -- summability over pairs
  have sA : Summable fun p => Fv f X p :=
    summable_Fv hf hX (n := 0) (by norm_num) zero_le_one (fun p => by simp)
  have sB : Summable fun p : Pt ℤ × Pt ℤ => Fv f X p * ((p.1 0 : ℤ) : ℝ) ^ 2 :=
    summable_Fv hf hX (n := 2) (by norm_num) zero_le_one (fun p => by
      rw [abs_mul, abs_pow, mul_comm, one_mul]
      exact mul_le_mul_of_nonneg_right (sq_le_bse p (abs_fst_le_bse p)) (abs_nonneg _))
  have sC : Summable fun p : Pt ℤ × Pt ℤ => Fv f X p * ((p.2 0 : ℤ) : ℝ) ^ 2 :=
    summable_Fv hf hX (n := 2) (by norm_num) zero_le_one (fun p => by
      rw [abs_mul, abs_pow, mul_comm, one_mul]
      exact mul_le_mul_of_nonneg_right (sq_le_bse p (abs_snd_le_bse p)) (abs_nonneg _))
  have sD : Summable fun p : Pt ℤ × Pt ℤ => ((p.1 0 : ℤ) : ℝ) * ((p.2 0 : ℤ) : ℝ) * Fv f X p :=
    summable_Fv hf hX (n := 2) (by norm_num) zero_le_one (fun p => by
      rw [abs_mul, abs_mul, one_mul, sq]
      have h1 := abs_fst_le_bse p
      have h2 := abs_snd_le_bse p
      exact mul_le_mul_of_nonneg_right (mul_le_mul h1 h2 (abs_nonneg _) (by linarith [one_le_bse p]))
        (abs_nonneg _))
  have sE : Summable fun p : Pt ℤ × Pt ℤ =>
      Fv f X p * (((p.2 0 : ℤ) : ℝ) - ((p.1 0 : ℤ) : ℝ)) ^ 2 :=
    summable_Fv hf hX (n := 2) (C := 4) (by norm_num) (by norm_num) (fun p => by
      rw [abs_mul, abs_pow, mul_comm]
      have := pow_le_pow_left₀ (abs_nonneg _) (abs_diff_le p) 2
      exact mul_le_mul_of_nonneg_right (by nlinarith) (abs_nonneg _))
  have sF : Summable fun p : Pt ℤ × Pt ℤ =>
      |Fv f X p| * |((p.2 0 : ℤ) : ℝ) - ((p.1 0 : ℤ) : ℝ)| ^ 3 :=
    summable_Fv hf hX (n := 3) (C := 8) (by norm_num) (by norm_num) (fun p => by
      rw [abs_mul, abs_abs, abs_pow, abs_abs, mul_comm]
      have := pow_le_pow_left₀ (abs_nonneg _) (abs_diff_le p) 3
      exact mul_le_mul_of_nonneg_right (by nlinarith) (abs_nonneg _))
  -- the sheared families
  have tA : Summable fun q => Fv f X (Lib.Torus.shiftEquiv_F2_1 q) := (Lib.Torus.shiftEquiv_F2_1.summable_iff).2 sA
  have eE : (fun q : Pt ℤ × Pt ℤ => Fv f X (Lib.Torus.shiftEquiv_F2_1 q) * ((q.1 0 : ℤ) : ℝ) ^ 2) =
      (fun p : Pt ℤ × Pt ℤ => Fv f X p * (((p.2 0 : ℤ) : ℝ) - ((p.1 0 : ℤ) : ℝ)) ^ 2) ∘ Lib.Torus.shiftEquiv_F2_1 := by
    funext q
    simp only [Function.comp, shear_diff]
  have tE : Summable fun q : Pt ℤ × Pt ℤ => Fv f X (Lib.Torus.shiftEquiv_F2_1 q) * ((q.1 0 : ℤ) : ℝ) ^ 2 := by
    rw [eE]; exact (Lib.Torus.shiftEquiv_F2_1.summable_iff).2 sE
  have eF : (fun q : Pt ℤ × Pt ℤ => |Fv f X (Lib.Torus.shiftEquiv_F2_1 q)| * |((q.1 0 : ℤ) : ℝ)| ^ 3) =
      (fun p : Pt ℤ × Pt ℤ => |Fv f X p| * |((p.2 0 : ℤ) : ℝ) - ((p.1 0 : ℤ) : ℝ)| ^ 3) ∘ Lib.Torus.shiftEquiv_F2_1 := by
    funext q
    simp only [Function.comp, shear_diff]
  have tF : Summable fun q : Pt ℤ × Pt ℤ => |Fv f X (Lib.Torus.shiftEquiv_F2_1 q)| * |((q.1 0 : ℤ) : ℝ)| ^ 3 := by
    rw [eF]; exact (Lib.Torus.shiftEquiv_F2_1.summable_iff).2 sF
  -- the moments of `κ`
  set κ : Pt ℤ → ℝ := fun z => densityForm f ![((0 : Pt ℤ), (1 : Dir)), (z, (1 : Dir))] ![X, X]
    with hκ
  have hκ' : κ = fun z => ∑' y, Fv f X (Lib.Torus.shiftEquiv_F2_1 (z, y)) := funext fun z => kappa_eq hf X z
  have h0 : Summable κ := by rw [hκ']; exact tA.prod
  have hκ2 : (fun z : Pt ℤ => κ z * ((z 0 : ℤ) : ℝ) ^ 2) =
      fun z => ∑' y, Fv f X (Lib.Torus.shiftEquiv_F2_1 (z, y)) * ((z 0 : ℤ) : ℝ) ^ 2 := by
    funext z; rw [hκ', tsum_mul_right]
  have h2 : Summable fun z : Pt ℤ => κ z * ((z 0 : ℤ) : ℝ) ^ 2 := by
    rw [hκ2]; exact tE.prod
  have h3 : Summable fun z : Pt ℤ => |κ z| * |((z 0 : ℤ) : ℝ)| ^ 3 := by
    refine Summable.of_nonneg_of_le (fun z => by positivity) (fun z => ?_) tF.prod
    rw [hκ']
    dsimp only
    rw [tsum_mul_right]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have hs : Summable fun y : Pt ℤ => ‖Fv f X (Lib.Torus.shiftEquiv_F2_1 (z, y))‖ := by
      have := tA.abs.prod_factor z
      simp only [← Real.norm_eq_abs] at this
      exact this
    have := norm_tsum_le_tsum_norm hs
    simp only [Real.norm_eq_abs] at this
    exact this
  obtain ⟨K, hK⟩ := kappa_bound (densityForm f) π hπ X hX
  have hM := second_moment κ (fun z => ((z 0 : ℤ) : ℝ)) π K h0 h2 h3 hK
  -- the moment through the flux identities
  have hTB : ∑' p : Pt ℤ × Pt ℤ, Fv f X p * ((p.1 0 : ℤ) : ℝ) ^ 2 = 0 := by
    rw [sB.tsum_prod]
    refine (tsum_congr fun y => ?_).trans tsum_zero
    dsimp only
    rw [tsum_mul_right]
    have : ∑' w, Fv f X (y, w) = 0 := flux_right hf hgrad (y, 1) X X
    rw [this, zero_mul]
  have hTC : ∑' p : Pt ℤ × Pt ℤ, Fv f X p * ((p.2 0 : ℤ) : ℝ) ^ 2 = 0 := by
    have sC' : Summable fun q : Pt ℤ × Pt ℤ => Fv f X q.swap * ((q.1 0 : ℤ) : ℝ) ^ 2 :=
      (Equiv.prodComm (Pt ℤ) (Pt ℤ)).summable_iff.2 sC
    have e : ∑' p : Pt ℤ × Pt ℤ, Fv f X p * ((p.2 0 : ℤ) : ℝ) ^ 2 =
        ∑' q : Pt ℤ × Pt ℤ, Fv f X q.swap * ((q.1 0 : ℤ) : ℝ) ^ 2 :=
      ((Equiv.prodComm (Pt ℤ) (Pt ℤ)).tsum_eq
        (fun p : Pt ℤ × Pt ℤ => Fv f X p * ((p.2 0 : ℤ) : ℝ) ^ 2)).symm
    rw [e, sC'.tsum_prod]
    refine (tsum_congr fun y' => ?_).trans tsum_zero
    simp only [Prod.swap_prod_mk]
    rw [tsum_mul_right]
    have : ∑' w, Fv f X (w, y') = 0 := flux_left hf hgrad (y', 1) X X
    rw [this, zero_mul]
  have hM' : ∑' z, κ z * ((z 0 : ℤ) : ℝ) ^ 2 =
      -2 * ∑' p : Pt ℤ × Pt ℤ, ((p.1 0 : ℤ) : ℝ) * ((p.2 0 : ℤ) : ℝ) * Fv f X p := by
    have hsh : ∑' q : Pt ℤ × Pt ℤ, Fv f X (Lib.Torus.shiftEquiv_F2_1 q) * ((q.1 0 : ℤ) : ℝ) ^ 2 =
        ∑' p : Pt ℤ × Pt ℤ, Fv f X p * (((p.2 0 : ℤ) : ℝ) - ((p.1 0 : ℤ) : ℝ)) ^ 2 := by
      rw [eE]
      exact Lib.Torus.shiftEquiv_F2_1.tsum_eq (fun p : Pt ℤ × Pt ℤ =>
        Fv f X p * (((p.2 0 : ℤ) : ℝ) - ((p.1 0 : ℤ) : ℝ)) ^ 2)
    rw [hκ2, ← tE.tsum_prod, hsh]
    have e : ∀ p : Pt ℤ × Pt ℤ, Fv f X p * (((p.2 0 : ℤ) : ℝ) - ((p.1 0 : ℤ) : ℝ)) ^ 2 =
        Fv f X p * ((p.2 0 : ℤ) : ℝ) ^ 2 -
          2 * (((p.1 0 : ℤ) : ℝ) * ((p.2 0 : ℤ) : ℝ) * Fv f X p) +
          Fv f X p * ((p.1 0 : ℤ) : ℝ) ^ 2 := fun p => by ring
    rw [tsum_congr e, (sC.sub (sD.mul_left 2)).tsum_add sB, sC.tsum_sub (sD.mul_left 2),
      sD.tsum_mul_left, hTB, hTC]
    ring
  rw [two_densityCoeff]
  linarith

theorem proof : ∀ (N : ℕ), _root_.YMFlow.M2.FieldMaxwell.Stmt N := by
  intro N X hX f hf hgrad π hπ
  exact ⟨first_claim X hX f hf hgrad π hπ, fun h1 => by simp [densityCoeff, h1]⟩

end YMFlow.M2.Proofs.FieldMaxwell
