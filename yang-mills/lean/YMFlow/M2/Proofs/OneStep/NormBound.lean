module

public import YMFlow.M2.Proofs.OneStep.GDeriv
public import YMFlow.Lib.Gaussian.Gaussian02
public import YMFlow.Lib.Taylor.Taylor11

/-!
# p.onestep, Step 2: `|λ_m|` is bounded by the norm of `G`

The norm (e.norm) is subadditive (`normDOf_le_add3`, `coordDerivMax_add3`); the second moment
`Σ_z |kG((0,i),(z,i))| z_j²` of the scalar kernel of a second derivative at the flat field is at most the norm
`‖·‖_D`, `D ≥ 2`, of the function (`moment_le_normDOf`: the sum over `e_2` with the weight
`(1 + diam)^D ≥ z_j²` at the field `0` and the link `e_1 = (0,i)`). With `Lambda.lean` and `GDeriv.lean`:
`|λ_m| ≤ ½ ‖G‖_D` (`abs_lambda_le_normD`; 09:486, `|λ_m| ≤ C ‖D²G(0)‖_{(4)} ≤ C ‖G‖_4`, read here through the
symbol instead of l.quadratic).
-/

public section

namespace YMFlow.M2.Proofs.OneStep

open YMFlow YMFlow.M2
open scoped ENNReal NNReal

variable {N : ℕ} {ε : ℝ} {K : Construction N ε} {q : ℕ}

/-- **The norm (e.norm) is subadditive.** -/
theorem normDOf_le_add3 {d d1 d2 d3 : (j : ℕ) → Field ℤ (Lie N) → (Fin j → Link ℤ) → ℝ≥0∞}
    (h : ∀ j A es, d j A es ≤ d1 j A es + d2 j A es + d3 j A es) (β D : ℝ) :
    normDOf d β D ≤ normDOf d1 β D + normDOf d2 β D + normDOf d3 β D := by
  unfold normDOf
  refine iSup₂_le fun j hj => iSup₂_le fun A hA => iSup_le fun e₁ => ?_
  refine (ENNReal.tsum_le_tsum fun es => mul_le_mul_right (h _ _ _) _).trans ?_
  simp only [mul_add]
  rw [ENNReal.tsum_add, ENNReal.tsum_add]
  refine add_le_add (add_le_add ?_ ?_) ?_ <;>
    exact le_iSup₂_of_le j hj (le_iSup₂_of_le A hA (le_iSup_of_le e₁ le_rfl))

/-- **`coordDerivMax` is subadditive.** -/
theorem coordDerivMax_add3 {j : ℕ} {d d1 d2 d3 : (Fin j → Lie N) → ℝ}
    (h : ∀ Xs, d Xs = d1 Xs + d2 Xs + d3 Xs) :
    coordDerivMax d ≤ coordDerivMax d1 + coordDerivMax d2 + coordDerivMax d3 := by
  rw [YMFlow.Lib.Gaussian.coordDerivMax_eq]
  refine iSup_le fun as => ?_
  rw [h]
  refine (enorm_add_le _ _).trans (add_le_add ((enorm_add_le _ _).trans (add_le_add ?_ ?_)) ?_) <;>
    exact YMFlow.Lib.Gaussian.le_coordDerivMax _ as

private theorem cons_two (e e' : Link ℤ) : (Fin.cons e (fun _ : Fin 1 => e') : Fin 2 → Link ℤ) = ![e, e'] := by
  funext i
  fin_cases i <;> rfl

/-- The entries of a scalar part are at most the largest coefficient. -/
private theorem enorm_scalarPart_le (F2 : Link ℤ → Link ℤ → Lie N → Lie N → ℝ) (e e' : Link ℤ) (M : ℝ≥0∞)
    (hM : ∀ a, ‖F2 e e' (stdOrthonormalBasis ℝ (Lie N) a) (stdOrthonormalBasis ℝ (Lie N) a)‖ₑ ≤ M) :
    ENNReal.ofReal |scalarPart F2 e e'| ≤ M := by
  unfold scalarPart
  set d := Module.finrank ℝ (Lie N)
  rcases Nat.eq_zero_or_pos d with hd | hd
  · simp [d, hd]
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd
  rw [abs_mul, abs_inv, Nat.abs_cast, ENNReal.ofReal_mul (inv_nonneg.2 hdr.le)]
  refine (mul_le_mul_right (ENNReal.ofReal_le_ofReal (Finset.abs_sum_le_sum_abs _ _)) _).trans ?_
  rw [ENNReal.ofReal_sum_of_nonneg fun a _ => abs_nonneg _]
  simp only [← Real.enorm_eq_ofReal_abs]
  refine (mul_le_mul_right (Finset.sum_le_sum fun a _ => hM a) _).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
    ENNReal.ofReal_inv_of_pos hdr]
  have : ENNReal.ofReal (d : ℝ) = (d : ℝ≥0∞) := ENNReal.ofReal_natCast d
  rw [this, ENNReal.inv_mul_cancel (by exact_mod_cast hd.ne') (ENNReal.natCast_ne_top d), one_mul]

/-- **The second moment of the scalar kernel of a second derivative at `0` is at most its norm**, `D ≥ 2`. -/
theorem moment_le_normDOf (dg : (j : ℕ) → Field ℤ (Lie N) → (Fin j → Link ℤ) → ℝ≥0∞)
    (F2 : Link ℤ → Link ℤ → Lie N → Lie N → ℝ)
    (hdg : ∀ e e' a, ‖F2 e e' (stdOrthonormalBasis ℝ (Lie N) a) (stdOrthonormalBasis ℝ (Lie N) a)‖ₑ ≤
      dg 2 0 ![e, e'])
    {β D : ℝ} (hβ : 1 ≤ β) (hD : 2 ≤ D) (i j : Dir) (hfin : normDOf dg β D ≠ ⊤) :
    Summable (fun z : Pt ℤ => |scalarPart F2 (0, i) (z, i)| * (z j : ℝ) ^ 2) ∧
      ∑' z : Pt ℤ, |scalarPart F2 (0, i) (z, i)| * (z j : ℝ) ^ 2 ≤ (normDOf dg β D).toReal := by
  set f : Pt ℤ → ℝ := fun z => |scalarPart F2 (0, i) (z, i)| * (z j : ℝ) ^ 2
  have hf0 : ∀ z, 0 ≤ f z := fun z => mul_nonneg (abs_nonneg _) (sq_nonneg _)
  have hA : ∀ e : Link ℤ, ‖(0 : Field ℤ (Lie N)) e‖ ≤ Real.log β ^ D := fun e => by
    simpa using Real.rpow_nonneg (Real.log_nonneg hβ) D
  have hle : ∑' z, ENNReal.ofReal (f z) ≤ normDOf dg β D := by
    have hinj : Function.Injective fun z : Pt ℤ => (fun _ : Fin 1 => ((z, i) : Link ℤ)) := by
      intro z z' hz
      have := congrFun hz 0
      simpa using this
    refine le_trans ?_ (le_iSup₂_of_le 1 (by simp) (le_iSup₂_of_le 0 hA (le_iSup_of_le ((0 : Pt ℤ), i)
      le_rfl)))
    refine le_trans ?_ (ENNReal.tsum_comp_le_tsum_of_injective hinj _)
    refine ENNReal.tsum_le_tsum fun z => ?_
    simp only [cons_two]
    rw [show f z = (z j : ℝ) ^ 2 * |scalarPart F2 (0, i) (z, i)| from mul_comm _ _,
      ENNReal.ofReal_mul (sq_nonneg _)]
    refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_)
      (enorm_scalarPart_le F2 _ _ _ fun a => hdg _ _ a)
    have hz := YMFlow.Lib.Taylor.abs_coord_le_QuadEven z j
    have hd : (pdist (0 : Pt ℤ) z : ℝ) ≤ (tupleDiam ![((0 : Pt ℤ), i), ((z, i) : Link ℤ)] : ℝ) := by
      have : ldist (![((0 : Pt ℤ), i), ((z, i) : Link ℤ)] 0) (![((0 : Pt ℤ), i), ((z, i) : Link ℤ)] 1) ≤
          tupleDiam ![((0 : Pt ℤ), i), ((z, i) : Link ℤ)] :=
        Finset.le_sup (f := fun st : Fin 2 × Fin 2 => ldist (![((0 : Pt ℤ), i), ((z, i) : Link ℤ)] st.1)
          (![((0 : Pt ℤ), i), ((z, i) : Link ℤ)] st.2)) (Finset.mem_univ ((0 : Fin 2), (1 : Fin 2)))
      exact_mod_cast this
    set t : ℝ := (tupleDiam ![((0 : Pt ℤ), i), ((z, i) : Link ℤ)] : ℝ)
    have ht : 0 ≤ t := Nat.cast_nonneg _
    calc (z j : ℝ) ^ 2 = |(z j : ℝ)| ^ 2 := (sq_abs _).symm
      _ ≤ (1 + t) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (by linarith) 2
      _ = (1 + t) ^ (2 : ℝ) := (Real.rpow_natCast _ 2).symm
      _ ≤ (1 + t) ^ D := Real.rpow_le_rpow_of_exponent_le (by linarith) hD
  have hne : ∑' z, ENNReal.ofReal (f z) ≠ ⊤ := ne_top_of_le_ne_top hfin hle
  have hs : Summable f := by
    have := ENNReal.summable_toReal hne
    simpa [ENNReal.toReal_ofReal (hf0 _)] using this
  refine ⟨hs, ?_⟩
  rw [← ENNReal.toReal_ofReal (tsum_nonneg hf0), ENNReal.ofReal_tsum_of_nonneg hf0 hs]
  exact ENNReal.toReal_mono hfin hle

/-- The size of the derivatives of `G` (their largest coefficient in the basis). -/
@[expose] noncomputable def gNormFn (Fd : PertFlow K q) (F : Flow K) (m : ℕ) (hm1 : F.Def (m + 1)) :
    (j : ℕ) → Field ℤ (Lie N) → (Fin j → Link ℤ) → ℝ≥0∞ :=
  fun _ B es => coordDerivMax fun Xs => gDeriv Fd F m hm1 B es Xs

/-- **`|λ_m| ≤ ½ ‖G‖_D`** (09:486), for `D ≥ 2`, when the norm is finite. -/
theorem abs_lambda_le_normD (hTM : TorusMoment.Stmt N ε K) (Fd : PertFlow K q) (F : Flow K) (m : ℕ)
    (hm1 : F.Def (m + 1)) {D : ℝ} (hD : 2 ≤ D)
    (hfin : normDOf (gNormFn Fd F m hm1) (F.βs m) D ≠ ⊤) :
    |F.lambdaSeq q Fd.a m| ≤ (normDOf (gNormFn Fd F m hm1) (F.βs m) D).toReal / 2 := by
  have hβ : 1 ≤ F.βs m := by linarith [YMFlow.Lib.Misc.three_le_beta hm1.prev]
  have hdg : ∀ (e e' : Link ℤ) (a : LieIdx N),
      ‖gDeriv Fd F m hm1 0 ![e, e'] ![stdOrthonormalBasis ℝ (Lie N) a, stdOrthonormalBasis ℝ (Lie N) a]‖ₑ ≤
        gNormFn Fd F m hm1 2 0 ![e, e'] := by
    intro e e' a
    have h := YMFlow.Lib.Gaussian.le_coordDerivMax (fun Xs => gDeriv Fd F m hm1 0 ![e, e'] Xs) ![a, a]
    have hb : YMFlow.Lib.Gaussian.bas ![a, a] =
        ![stdOrthonormalBasis ℝ (Lie N) a, stdOrthonormalBasis ℝ (Lie N) a] := by
      funext r
      fin_cases r <;> rfl
    rw [hb] at h
    exact h
  obtain ⟨hs, hle⟩ := moment_le_normDOf (gNormFn Fd F m hm1)
    (fun e e' X Y => gDeriv Fd F m hm1 0 ![e, e'] ![X, Y]) hdg hβ hD 0 1 hfin
  rw [← kG_eq_scalarPart] at hs hle
  have := abs_lambda_le hTM Fd F m hm1 (i := 0) (j := 1) (by decide) hs
  linarith

end YMFlow.M2.Proofs.OneStep
