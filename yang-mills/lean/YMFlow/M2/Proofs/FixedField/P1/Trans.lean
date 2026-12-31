module

public import YMFlow.M2.Proofs.FixedField.P1.Rot
public import YMFlow.M2.Proofs.FixedField.S4.TzLim
public import YMFlow.M2.Proofs.FixedField.S4.Near
public import YMFlow.M2.Proofs.FixedField.S4.TEnv3
public import YMFlow.M2.Proofs.FixedField.S4.TorDer
public import YMFlow.Lib.Graphs.Graphs01
public import YMFlow.Lib.Misc.Misc02
public import YMFlow.Lib.SUChart.SUChart10
public import YMFlow.Lib.Taylor.Taylor10
public import YMFlow.Lib.Series.Series02
import YMFlow.Lib.Misc.Misc14

/-!
# l.fixedfield (i), helper: coarse translations

`Φ(θ_{by}U, θ_yV)` differs from `Φ(U,V)` only by the relabelling of the links (`phiDiffZ_translate`), so the
critical point is covariant (`ustar_translate`, by uniqueness) and so is the second derivative
(`critHessZ_translate`). Hence for every `y` the logarithm at `θ_yV`, moved back by `by`, is a logarithm at `V`
(`shift_family`): the family `V ↦ log 𝒞(θ_yV)(· - by, · - by)` satisfies `IsCritFamZ`. The kernels have
exponential decay by x.critcoeff at order `0` (`decM_of_boundZ`).
-/

@[expose] public section

noncomputable section

open scoped Topology
open Filter

namespace YMFlow.M2.Proofs.FixedField.P1

open YMFlow

variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ}

/-! ## The translation of the free coordinates -/

/-- The links translated by `bv`. -/
def shiftL (b : ℕ) (v : Pt ℤ) : Link ℤ ≃ Link ℤ where
  toFun e := (e.1 + coarseZ b v, e.2)
  invFun e := (e.1 + coarseZ b (-v), e.2)
  left_inv e := by
    refine Prod.ext ?_ rfl
    funext i; simp [coarseZ]
  right_inv e := by
    refine Prod.ext ?_ rfl
    funext i; simp [coarseZ]

/-- The translation by `bv` as a move of the free coordinates (no rotation). -/
def xfT (b : ℕ) (v : Pt ℤ) : Xf b N where
  σ := shiftL b v
  tree e := YMFlow.Lib.Graphs.inTree_shift b e v
  dist e e' := YMFlow.Lib.Taylor.pdist_add_right _ _ _
  O _ := 1
  orth _ := by simp
  orth' _ := by simp

theorem trR_xfT (b : ℕ) (v : Pt ℤ) (H : FreeLinkZ b N → FreeLinkZ b N → ℝ) (p p' : FreeLinkZ b N) :
    (xfT b v).trR H p p' = H ((xfT b v).mv p p.1.2) ((xfT b v).mv p' p'.1.2) := by
  simp only [Xf.trR, xfT, Matrix.one_apply]
  rw [Finset.sum_eq_single p.1.2 (fun β _ hb => by simp [Ne.symm hb]) (by simp)]
  rw [Finset.sum_eq_single p'.1.2 (fun β _ hb => by simp [Ne.symm hb]) (by simp)]
  simp

theorem xfT_mv_link (b : ℕ) (v : Pt ℤ) (p : FreeLinkZ b N) (β : LieIdx N) :
    ((xfT b v).mv p β).1 = ((p.1.1.1 + coarseZ b v, p.1.1.2), β) := rfl

/-! ## `Φ` and the critical point under translations -/

theorem diff_translate (W : LocalTerms N c Cj) (x : Pt ℤ) (U V : Field ℤ (SU N)) :
    W.diff (translate x U) (translate x V) = W.diff U V := by
  unfold LocalTerms.diff
  let e : Pt ℤ × Finset (Link ℤ) ≃ Pt ℤ × Finset (Link ℤ) := (Equiv.addRight x).prodCongr (Equiv.refl _)
  conv_rhs => rw [← e.tsum_eq]
  refine tsum_congr fun t => ?_
  simp only [YMFlow.Lib.Misc.translate_translate, e, Equiv.prodCongr_apply, Equiv.coe_addRight,
    Equiv.coe_refl, Prod.map_fst, Prod.map_snd, id]

theorem phiDiffZ_translate (K : Construction N ε) (W0 : LocalAction N c Cj) (y : Pt ℤ)
    (V U₀ U : Field ℤ (SU N)) :
    PhiDiffZ K W0 (translate y V) (translate (coarseZ K.b y) U₀) (translate (coarseZ K.b y) U) =
      PhiDiffZ K W0 V U₀ U := by
  unfold PhiDiffZ
  rw [diff_translate]
  congr 1
  let e : Link ℤ ≃ Link ℤ := (Equiv.addRight y).prodCongr (Equiv.refl _)
  conv_rhs => rw [← e.tsum_eq]
  refine tsum_congr fun f => ?_
  simp only [YMFlow.Lib.Misc.translate_translate, e, Equiv.prodCongr_apply, Equiv.coe_addRight,
    Equiv.coe_refl, Prod.map_fst, Prod.map_snd, id, Lib.Misc.coarseZ_add]
  rfl

theorem expMul_translate (x : Pt ℤ) (A : Field ℤ (Lie N)) (U : Field ℤ (SU N)) :
    expMul A (translate x U) = translate x (expMul (translate (-x) A) U) := by
  funext e
  simp [expMul, translate]

theorem translate_atLink (x : Pt ℤ) (e : Link ℤ) (X : Lie N) :
    translate (-x) (atLink e X) = atLink (e.1 + x, e.2) X := by
  funext f
  simp only [translate, atLink, Pi.single_apply]
  congr 1
  apply propext
  constructor
  · rintro h; rw [← h]; simp
  · rintro h; rw [h]; simp

theorem translate_smul (x : Pt ℤ) (s : ℝ) (A : Field ℤ (Lie N)) :
    translate x (s • A) = s • translate x A := rfl

theorem isCriticalZ_translate (K : Construction N ε) (W0 : LocalAction N c Cj) {r : ℝ} (y : Pt ℤ)
    {V U : Field ℤ (SU N)} (h : IsCriticalZ K W0 r V U) :
    IsCriticalZ K W0 r (translate y V) (translate (coarseZ K.b y) U) := by
  obtain ⟨⟨hT, hR⟩, -, hD⟩ := h
  have htree : ∀ e, inTree K.b (e.1 + coarseZ K.b y, e.2) ↔ inTree K.b e := fun e =>
    YMFlow.Lib.Graphs.inTree_shift K.b e y
  refine ⟨⟨fun e he => hT _ ((htree e).2 he), fun e he => hR _ (fun h => he ((htree e).1 h))⟩,
    fun e he => hT _ ((htree e).2 he), fun e he X => ?_⟩
  have h1 := hD (e.1 + coarseZ K.b y, e.2) (fun h => he ((htree e).1 h)) X
  refine h1.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
  show PhiDiffZ K W0 (translate y V) (translate (coarseZ K.b y) U)
      (expMul (s • atLink e X) (translate (coarseZ K.b y) U)) = _
  rw [expMul_translate, translate_smul, translate_atLink, phiDiffZ_translate]

theorem critHessZ_translate (K : Construction N ε) (W0 : LocalAction N c Cj) (y : Pt ℤ)
    (V U : Field ℤ (SU N)) (p p' : FreeLinkZ K.b N) :
    critHessZ K W0 (translate y V) (translate (coarseZ K.b y) U) p p' =
      critHessZ K W0 V U ((xfT K.b y).mv p p.1.2) ((xfT K.b y).mv p' p'.1.2) := by
  unfold critHessZ
  have e1 : (fun A => PhiDiffZ K W0 (translate y V) (translate (coarseZ K.b y) U)
      (expMul A (translate (coarseZ K.b y) U))) =
      fun A => (fun W : Field ℤ (SU N) => PhiDiffZ K W0 V U (fun e => W e * U e))
        (translate (-coarseZ K.b y) (expField A)) := by
    funext A
    rw [expMul_translate, phiDiffZ_translate]
    rfl
  rw [e1]
  refine (YMFlow.Lib.SUChart.dirDeriv_translate (fun W => PhiDiffZ K W0 V U fun e => W e * U e)
    (-coarseZ K.b y) _ _).trans ?_
  congr 1
  funext i
  fin_cases i <;> simp [xfT_mv_link]

/-! ## Decay of the second derivative -/

theorem pdist_le_cellZ {b : ℕ} (hb : 0 < b) (x x' : Pt ℤ) :
    (pdist x x' : ℝ) ≤ b * pdist (cellZ b x) (cellZ b x') + 2 * b := by
  have key : pdist x x' ≤ b * pdist (cellZ b x) (cellZ b x') + 2 * b := by
    unfold pdist
    refine Finset.sup_le fun j _ => ?_
    have h1 := S4.cellZ_near hb x j
    have h2 := S4.cellZ_near hb x' j
    have h3 : CoordAbs.cabs (cellZ b x j - cellZ b x' j) ≤ pdist (cellZ b x) (cellZ b x') :=
      YMFlow.Lib.LatticeSym.cabs_le_pdist _ _ j
    change Int.natAbs (x j - x' j) ≤ _
    change Int.natAbs (cellZ b x j - cellZ b x' j) ≤ _ at h3
    have h4 : |cellZ b x j - cellZ b x' j| ≤ (pdist (cellZ b x) (cellZ b x') : ℤ) := by
      rw [Int.abs_eq_natAbs]; exact_mod_cast h3
    have h5 : |x j - x' j| ≤ (b : ℤ) * |cellZ b x j - cellZ b x' j| + 2 * b := by
      have e : x j - x' j = -((b : ℤ) * cellZ b x j - x j) + (b : ℤ) * (cellZ b x j - cellZ b x' j) +
          ((b : ℤ) * cellZ b x' j - x' j) := by ring
      rw [e]
      have h7 := abs_add_three (-((b : ℤ) * cellZ b x j - x j)) ((b : ℤ) * (cellZ b x j - cellZ b x' j))
        ((b : ℤ) * cellZ b x' j - x' j)
      rw [abs_neg, abs_mul, abs_of_pos (by exact_mod_cast hb : (0 : ℤ) < b)] at h7
      linarith
    have h6 : |x j - x' j| ≤ (b : ℤ) * pdist (cellZ b x) (cellZ b x') + 2 * b :=
      h5.trans (by nlinarith [abs_nonneg (cellZ b x j - cellZ b x' j)])
    rw [Int.abs_eq_natAbs] at h6
    exact_mod_cast h6
  exact_mod_cast key

/-- **The second derivative at the critical point decays**, from x.critcoeff at order `0`. -/
theorem decM_of_boundZ {K : Construction N ε} {W0 : LocalAction N c Cj} {r ρ c₁ C₁ : ℝ}
    (hBZ : CritCoeff.BoundZ K W0 r ρ 0 c₁ C₁) (hc₁ : 0 < c₁)
    {Ustar : Field ℤ (SU N) → Field ℤ (SU N)} {Cst Lst : Field ℤ (SU N) → FreeLinkZ K.b N → FreeLinkZ K.b N → ℝ}
    (hfam : IsCritFamZ K W0 r ρ Ustar Cst Lst) (V : Field ℤ (SU N)) (hV : ∀ f, absSU (V f) < ρ) :
    Xf.DecM fun p p' => (critHessZ K W0 V (Ustar V) p p' : ℂ) := by
  have hb : 0 < K.b := Lib.Misc.K_b_pos K
  have hbR : (0 : ℝ) < K.b := by exact_mod_cast hb
  refine ⟨c₁ / K.b, |C₁| * Real.exp (2 * c₁), div_pos hc₁ hbR, fun p p' => ?_⟩
  have h := ((hBZ Ustar Cst Lst hfam V hV).2 p p').1.2 Fin.elim0 Fin.elim0
  rw [S4.dirDeriv_zero_ord] at h
  simp only [coarseChart, S4.expMul_zero', Finset.univ_eq_empty, Finset.prod_empty, mul_one] at h
  rw [Complex.norm_real, Real.norm_eq_abs]
  refine h.trans ?_
  have hd : pdist (cellZ K.b p.1.1.1) (cellZ K.b p'.1.1.1) ≤
      ptDiam (Fin.append ![cellZ K.b p.1.1.1, cellZ K.b p'.1.1.1] fun i : Fin 0 => (Fin.elim0 i : Link ℤ).1) := by
    have h := YMFlow.Lib.Series.le_ptDiam
      (Fin.append ![cellZ K.b p.1.1.1, cellZ K.b p'.1.1.1] fun i : Fin 0 => (Fin.elim0 i : Link ℤ).1)
      (Fin.castAdd 0 0) (Fin.castAdd 0 1)
    rw [Fin.append_left, Fin.append_left] at h
    exact h
  have hd' := pdist_le_cellZ hb p.1.1.1 p'.1.1.1
  have hE : Real.exp (-(c₁ * ptDiam (Fin.append ![cellZ K.b p.1.1.1, cellZ K.b p'.1.1.1]
      fun i : Fin 0 => (Fin.elim0 i : Link ℤ).1))) ≤
      Real.exp (2 * c₁) * Real.exp (-(c₁ / K.b * pdist p.1.1.1 p'.1.1.1)) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    have h1 : (pdist (cellZ K.b p.1.1.1) (cellZ K.b p'.1.1.1) : ℝ) ≤ ptDiam (Fin.append
        ![cellZ K.b p.1.1.1, cellZ K.b p'.1.1.1] fun i : Fin 0 => (Fin.elim0 i : Link ℤ).1) := by
      exact_mod_cast hd
    have h2 : c₁ / K.b * pdist p.1.1.1 p'.1.1.1 ≤ c₁ * pdist (cellZ K.b p.1.1.1) (cellZ K.b p'.1.1.1) + 2 * c₁ := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hbR]
      nlinarith
    nlinarith
  calc C₁ * Real.exp (-(c₁ * ptDiam (Fin.append ![cellZ K.b p.1.1.1, cellZ K.b p'.1.1.1]
        fun i : Fin 0 => (Fin.elim0 i : Link ℤ).1)))
      ≤ |C₁| * (Real.exp (2 * c₁) * Real.exp (-(c₁ / K.b * pdist p.1.1.1 p'.1.1.1))) :=
        mul_le_mul (le_abs_self _) hE (Real.exp_pos _).le (abs_nonneg _)
    _ = _ := by ring

/-! ## The shifted families -/

variable {K : Construction N ε} {W0 : LocalAction N c Cj} {r ρ : ℝ}
  {Ustar : Field ℤ (SU N) → Field ℤ (SU N)} {Cst Lst : Field ℤ (SU N) → FreeLinkZ K.b N → FreeLinkZ K.b N → ℝ}

/-- **The critical point is covariant** under the coarse translations. -/
theorem ustar_translate (hB : CritField.Body K W0 r ρ) (hfam : IsCritFamZ K W0 r ρ Ustar Cst Lst) (y : Pt ℤ)
    (V : Field ℤ (SU N)) (hV : ∀ f, absSU (V f) ≤ ρ) :
    Ustar (translate y V) = translate (coarseZ K.b y) (Ustar V) := by
  obtain ⟨cH, -, hV', -⟩ := hB
  have htV : ∀ f, absSU (translate y V f) ≤ ρ := fun f => hV _
  exact (hV' _ htV).1.unique (hfam _ htV).1.1 (isCriticalZ_translate K W0 y (hfam V hV).1.1)

theorem mv_xfT_neg (y : Pt ℤ) (p : FreeLinkZ K.b N) :
    (xfT K.b y).mv ((xfT K.b (-y)).mv p p.1.2) ((xfT K.b (-y)).mv p p.1.2).1.2 = p := by
  apply Subtype.ext
  simp only [xfT_mv_link]
  refine Prod.ext (Prod.ext ?_ rfl) rfl
  funext i
  simp [coarseZ]

theorem critHessZ_shift (y : Pt ℤ) (V U : Field ℤ (SU N)) :
    (xfT K.b (-y)).trR (critHessZ K W0 (translate y V) (translate (coarseZ K.b y) U)) = critHessZ K W0 V U := by
  funext p p'
  rw [trR_xfT, critHessZ_translate, mv_xfT_neg, mv_xfT_neg]

/-- **The shifted family**: `V ↦ log 𝒞(θ_yV)(· - by, · - by)` is a logarithm at `V`. -/
theorem shift_family (hB : CritField.Body K W0 r ρ) (hfam : IsCritFamZ K W0 r ρ Ustar Cst Lst)
    (hdec : ∀ V : Field ℤ (SU N), (∀ f, absSU (V f) ≤ ρ) →
      Xf.DecM fun p p' => (critHessZ K W0 V (Ustar V) p p' : ℂ)) (y : Pt ℤ) :
    IsCritFamZ K W0 r ρ Ustar Cst (fun V => (xfT K.b (-y)).trR (Lst (translate y V))) := by
  intro V hV
  have htV : ∀ f, absSU (translate y V f) ≤ ρ := fun f => hV _
  obtain ⟨hC, -⟩ := hfam V hV
  obtain ⟨-, hL'⟩ := hfam _ htV
  refine ⟨hC, hC.1, hC.2.1, ?_⟩
  have hl := (xfT K.b (-y)).logPart_tr (hdec _ htV) hL'.2.2
  rw [ustar_translate hB hfam y V hV, critHessZ_shift] at hl
  exact hl

/-- The derivatives of an entry of a shifted family are those of the family at the translated links. -/
theorem dirDeriv_shift_entry (L : Field ℤ (SU N) → FreeLinkZ K.b N → FreeLinkZ K.b N → ℝ) (y : Pt ℤ)
    (p p' : FreeLinkZ K.b N) {k : ℕ} (es : Fin k → Link ℤ) (Xs : Fin k → Lie N) :
    dirDeriv (coarseChart (fun V => (xfT K.b (-y)).trR (L (translate y V)) p p') 1) 0 es Xs =
      dirDeriv (coarseChart (fun V => L V ((xfT K.b (-y)).mv p p.1.2) ((xfT K.b (-y)).mv p' p'.1.2)) 1) 0
        (fun i => ((es i).1 - y, (es i).2)) Xs := by
  let g : Field ℤ (SU N) → ℝ := fun W => L W ((xfT K.b (-y)).mv p p.1.2) ((xfT K.b (-y)).mv p' p'.1.2)
  have e1 : coarseChart (fun V => (xfT K.b (-y)).trR (L (translate y V)) p p') 1 =
      fun A => g (translate y (expField A)) := by
    funext A
    simp only [coarseChart, trR_xfT, S4.expMul_one_eq, g]
  have e2 : coarseChart (fun V => L V ((xfT K.b (-y)).mv p p.1.2) ((xfT K.b (-y)).mv p' p'.1.2)) 1 =
      fun A => g (expField A) := by
    funext A
    simp only [coarseChart, S4.expMul_one_eq, g]
  rw [e1, e2]
  exact YMFlow.Lib.SUChart.dirDeriv_translate g y es Xs

end YMFlow.M2.Proofs.FixedField.P1
