module

public import YMFlow.M3.Proofs.Compare.Reduce
public import YMFlow.M3.Proofs.Compare.Tpj
public import YMFlow.M3.Proofs.Compare.Fd
public import YMFlow.M3.Proofs.Compare.Step3

/-!
# l.compare: the assembly (B:722-755)

For each `R`, `ϑ ↦ 𝒱_R(ϑ)` is differentiable with the derivative at `θ` the difference of the derivative of
(e.functional) along the straight line of pairs (`fun_deriv`) and (e.var) for the cut variation by `χ_Rℳ₁`
(Step 1 `step1_deriv` and Step 3 `ward_cut`): `calV_deriv`. A bound of this difference uniform in `θ ∈ [0,1]` bounds
`𝒱_R(1) - 𝒱_R(0)` by the mean value theorem (`cmp_of_bd`).
-/

public section

noncomputable section

namespace YMFlow.M3.Proofs.Compare

open YMFlow YMFlow.M3 YMFlow.Lib.Ward

variable {N : ℕ} {ε : ℝ} {K : Construction N ε} {q : ℕ} {Fd : M2.PertFlow K q} {X : Lie N} {J : JointData N}

/-- The gauge variation of the fields by a kernel `ℳ` (B:732): `-𝒟ℳ - ℳ*𝒟*`. -/
@[expose] def varG (K : Construction N ε) (X : Lie N) (M : TKer N (Pt ℤ) JLink) : TKer N JLink JLink :=
  -((jointDker K.b X (l := 0) ![]).mul M) - M.adj.mul (jointDker K.b X (l := 0) ![]).adj

/-- The gauge variation of the ghosts by `ℳ`: `ℳ𝒦`. -/
@[expose] def varN {c₀ : ℝ} {Cj₀ : ℕ → ℝ} (K : Construction N ε) (W0 : LocalAction N c₀ Cj₀) (X : Lie N) (M : TKer N (Pt ℤ) JLink) :
    TKer N (Pt ℤ) JLink :=
  M.mul (jointKker K W0 X)

/-- The cut generator `χ_Rℳ`. -/
@[expose] def cutM (K : Construction N ε) (χ : ℝ → ℝ) (R : ℝ) (M : TKer N (Pt ℤ) JLink) : TKer N (Pt ℤ) JLink :=
  M.cutoff (finePtSites K.b) (jointLinkSites K.b) (chiR χ R)

/-- **The derivative of the difference of `𝒱_R` at `θ`** (Steps 1 and 3, B:722, B:732). -/
@[expose] def dV (K : Construction N ε) (Fd : M2.PertFlow K q) (X : Lie N) (H : HaarChart N) (J : JointData N)
    (χ : ℝ → ℝ) (R θ : ℝ) (M : TKer N (Pt ℤ) JLink) : ℝ :=
  dF K X (Fd.Winf 0) (Fd.Winf 1) H (J.pairTheta K X R θ).1 ((J.pairPlus K X R).1 - (J.pairMinus K X R).1)
      (J.pairTheta K X R θ).2 ((J.pairPlus K X R).2 - (J.pairMinus K X R).2) (chiR χ R) 2 -
    (jointSpace K (Fd.Winf 0) X (Fd.Winf 1) H).functionalVar (J.pairTheta K X R θ).1.lab
      (J.pairTheta K X R θ).2.lab (varG K X (cutM K χ R M)).lab (varN K (Fd.Winf 0) X (cutM K χ R M)).lab 2

theorem pairTheta_line (R θ ϑ : ℝ) :
    J.pairTheta K X R ϑ = ((J.pairTheta K X R θ).1 + (ϑ - θ) • ((J.pairPlus K X R).1 - (J.pairMinus K X R).1),
      (J.pairTheta K X R θ).2 + (ϑ - θ) • ((J.pairPlus K X R).2 - (J.pairMinus K X R).2)) := by
  simp only [JointData.pairTheta, Prod.mk.injEq]
  constructor <;> module

/-- **`𝒱_R` is differentiable in `ϑ`**, with the derivative `dV` at `θ`. -/
theorem calV_deriv (hW : Ward.Stmt N ε K) (hJ : Joint.Stmt N ε K) (hq : 2 ≤ q) (hX : ‖X‖ = 1)
    (hV : J.Valid K (Fd.Winf 0) X) (H : HaarChart N) {χ : ℝ → ℝ} (hχ : IsCutoff χ) {R : ℝ} (hR : 2 ≤ R)
    {M : TKer N (Pt ℤ) JLink} (hs : M.PairSymm X (finePtSites K.b) (jointLinkSites K.b))
    (eG : (J.pairPlus K X R).1 - (J.pairMinus K X R).1 = varG K X M)
    (eN : (J.pairPlus K X R).2 - (J.pairMinus K X R).2 = varN K (Fd.Winf 0) X M) {B : ℝ}
    (hB : ∀ (j : Fin 3) s s' α β, enorm4 ((finePtSites K.b).pos s - (jointLinkSites K.b).pos s') ≤ 2 * R →
      |taylorCoeff j (fun t => M.frame X (finePtSites K.b) (jointLinkSites K.b) t s s' α β)| ≤ B) (θ : ℝ) :
    HasDerivAt (fun ϑ => J.calV K (Fd.Winf 0) X (Fd.Winf 1) H χ R ϑ 2) (dV K Fd X H J χ R θ M) θ := by
  have h0 : ∀ _ : Unit, (0 : ℝ) ≤ 1 := fun _ => zero_le_one
  have pm := theta_isPair hJ hq hX hV hR 0
  have pp := theta_isPair hJ hq hX hV hR 1
  have pt := theta_isPair hJ hq hX hV hR θ
  have em : J.pairTheta K X R 0 = J.pairMinus K X R := by simp [JointData.pairTheta]
  have ep : J.pairTheta K X R 1 = J.pairPlus K X R := by simp [JointData.pairTheta]
  rw [em] at pm
  rw [ep] at pp
  have kG : KJ K.b (fun _ : Unit => 1) fun _ => (J.pairTheta K X R θ).1 := kg_of_poly pt.2.2.2.2.1
  have kN : KP K.b (fun _ : Unit => 1) fun _ => (J.pairTheta K X R θ).2 := kg_of_poly pt.2.2.2.2.2.2.2.2.1
  have kD : KJ K.b (fun _ : Unit => 1) fun _ => (J.pairPlus K X R).1 - (J.pairMinus K X R).1 := by
    have := polyGrowth_comb 1 (-1) pp.2.2.2.2.1 pm.2.2.2.2.1
    rw [one_smul, neg_one_smul, ← sub_eq_add_neg] at this
    exact kg_of_poly this
  have kE : KP K.b (fun _ : Unit => 1) fun _ => (J.pairPlus K X R).2 - (J.pairMinus K X R).2 := by
    have := polyGrowth_comb 1 (-1) pp.2.2.2.2.2.2.2.2.1 pm.2.2.2.2.2.2.2.2.1
    rw [one_smul, neg_one_smul, ← sub_eq_add_neg] at this
    exact kg_of_poly this
  have hf := fun_deriv K X (Fd.Winf 0) (Fd.Winf 1) H kG kD kN kE hχ hR θ 2
  have ht := step1_deriv hW hJ hq hX hV hR H hs eG eN θ 2
  have hw := (ward_cut hW hq Fd hX H hχ hR pt hs hB).2 2
  have e1 : (fun ϑ => J.calV K (Fd.Winf 0) X (Fd.Winf 1) H χ R ϑ 2) = fun ϑ =>
      (jointSpace K (Fd.Winf 0) X (Fd.Winf 1) H).functional
        ((J.pairTheta K X R θ).1 + (ϑ - θ) • ((J.pairPlus K X R).1 - (J.pairMinus K X R).1)).lab
        ((J.pairTheta K X R θ).2 + (ϑ - θ) • ((J.pairPlus K X R).2 - (J.pairMinus K X R).2)).lab (chiR χ R) 2 -
      (1 / 2) * ∑' p : (((Dir → Fin K.b) × Dir) × LieIdx N) × FLab N,
        coefProd ![fun m => (jointSpace K (Fd.Winf 0) X (Fd.Winf 1) H).tadpole (J.pairTheta K X R ϑ).1.lab
            (J.pairTheta K X R ϑ).2.lab ((Sum.inl (fineCellLab K.b p.1).1, (fineCellLab K.b p.1).2)) m,
          fun m => J.Go m (fineCellLab K.b p.1).1 p.2.1 (fineCellLab K.b p.1).2 p.2.2,
          fun m => (jointSpace K (Fd.Winf 0) X (Fd.Winf 1) H).tadpole (J.pairTheta K X R ϑ).1.lab
            (J.pairTheta K X R ϑ).2.lab (Sum.inl p.2.1, p.2.2) m] 2 := by
    funext ϑ
    have h1 := congrArg Prod.fst (pairTheta_line (J := J) (K := K) (X := X) R θ ϑ)
    have h2 := congrArg Prod.snd (pairTheta_line (J := J) (K := K) (X := X) R θ ϑ)
    simp only [JointData.calV]
    refine congrArg₂ (fun a b => a - b) ?_ rfl
    rw [h1, h2]
  rw [e1]
  refine (hf.sub (ht.const_mul (1 / 2))).congr_deriv ?_
  simp only [dV, varG, varN, cutM]
  rw [hw]
  ring

/-- **The mean value point**: `𝒱_R(1) - 𝒱_R(0) = dV(θ)` at some `θ ∈ [0,1]`. -/
theorem calV_mvt (hW : Ward.Stmt N ε K) (hJ : Joint.Stmt N ε K) (hq : 2 ≤ q) (hX : ‖X‖ = 1)
    (hV : J.Valid K (Fd.Winf 0) X) (H : HaarChart N) {χ : ℝ → ℝ} (hχ : IsCutoff χ) {R : ℝ} (hR : 2 ≤ R)
    {M : TKer N (Pt ℤ) JLink} (hs : M.PairSymm X (finePtSites K.b) (jointLinkSites K.b))
    (eG : (J.pairPlus K X R).1 - (J.pairMinus K X R).1 = varG K X M)
    (eN : (J.pairPlus K X R).2 - (J.pairMinus K X R).2 = varN K (Fd.Winf 0) X M) {B : ℝ}
    (hB : ∀ (j : Fin 3) s s' α β, enorm4 ((finePtSites K.b).pos s - (jointLinkSites K.b).pos s') ≤ 2 * R →
      |taylorCoeff j (fun t => M.frame X (finePtSites K.b) (jointLinkSites K.b) t s s' α β)| ≤ B) :
    ∃ θ, 0 ≤ θ ∧ θ ≤ 1 ∧
      J.calV K (Fd.Winf 0) X (Fd.Winf 1) H χ R 1 2 - J.calV K (Fd.Winf 0) X (Fd.Winf 1) H χ R 0 2 =
        dV K Fd X H J χ R θ M := by
  have hF := fun θ => calV_deriv hW hJ hq hX hV H hχ hR hs eG eN hB θ
  obtain ⟨ξ, hξ, e⟩ := exists_hasDerivAt_eq_slope (fun ϑ => J.calV K (Fd.Winf 0) X (Fd.Winf 1) H χ R ϑ 2)
    (fun θ => dV K Fd X H J χ R θ M) (zero_lt_one' ℝ) (fun x _ => (hF x).continuousAt.continuousWithinAt)
    (fun x _ => hF x)
  refine ⟨ξ, hξ.1.le, hξ.2.le, ?_⟩
  rw [e, sub_zero, div_one]

end YMFlow.M3.Proofs.Compare
