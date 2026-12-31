module

public import YMFlow.M456.Proofs.MovingMoments.Assembly
public import YMFlow.M456.Proofs.MovingMoments.Var
public import YMFlow.M456.Proofs.MovingMoments.CurlCov
public import YMFlow.M2.Statements.Main
public import YMFlow.Lib.Misc.Misc05
public import YMFlow.Lib.Misc.Misc13
public import YMFlow.Lib.OneStep.OneStep04
public import YMFlow.Lib.OneStep.OneStep06
public import YMFlow.Lib.Resolvent.Resolvent02
public import YMFlow.Lib.Taylor.Taylor26
public import YMFlow.Lib.Graphs.XR1

/-!
# l.movingmoments: Step 1 (13:257-259)

`d E_m[(Z_p·ξ)²] ≤ 2α E_m ρ(U(p))` (`Var`), the translation invariance of `μ_m` (M1 Hinv), and p.local with
`q = 1` for `ρ(U(p))` at the plaquettes `(0, ij)`: `E_m ρ(U(p)) ≤ f_{m,1}/α + C/α²`, `f_{m,0} = ρ(1) = 0`,
`f_{m,1} = gaussLeading 2 = d curlCov(C_m, p, p)/2`. The last identity is M1 `formGauss_two` (`F2Fact`),
the smoothness hypothesis of p.local is the library's `isCk_wil`.
-/

@[expose] public section

noncomputable section

open MeasureTheory

namespace YMFlow.M456.Proofs.MovingMoments

open YMFlow YMFlow.M456

variable {N : ℕ} {ε : ℝ} {L : ℕ+}

/-- M1 `formGauss_two` (Plaquette/Leading.lean), with the library's `momentStmt`. -/
def F2Fact (N : ℕ) : Prop :=
  ∀ (Γ : Kern) (X : Finset (Link ℤ)),
    (show Matrix (X × LieIdx N) (X × LieIdx N) ℝ from
      fun q q' => if q.2 = q'.2 then Γ q.1 q'.1 else 0).PosSemidef →
    (∀ (l : ℕ) (es : Fin l → Link ℤ), (covMat (N := N) Γ es).PosSemidef) →
    ∀ p : Plaq ℤ, (∀ s, p.links s ∈ X) →
      formGaussExp (derivForm (wilsonCoverTerm (N := N) p) X 2) 0 Γ =
        (Fintype.card (LieIdx N) : ℝ) * curlCov Γ p p

/-- The translation by `x` as a symmetry of the torus. -/
def transT (x : Pt (Torus L)) : Sym (Torus L) := ⟨1, fun _ => false, x⟩

theorem pull_transT (x : Pt (Torus L)) (U : Field (Torus L) (SU N)) (e : Link (Torus L)) :
    (transT x).pull U e = U (e.1 + x, e.2) := by
  have h : (transT x).apply e.1 = e.1 + x := by
    funext k
    simp only [Sym.apply, Sym.sgn, transT, Bool.false_eq_true, if_false, one_mul, Pi.add_apply]
    rfl
  have ha : (transT x).applyLink e = ((e.1 + x, e.2), true) := by
    rw [Sym.applyLink, ← h]
    rfl
  unfold Sym.pull
  rw [ha]
  rfl

theorem hol_pull_transT (x : Pt (Torus L)) (U : Field (Torus L) (SU N)) (ij : {ij : Dir × Dir // ij.1 < ij.2}) :
    hol ((transT x).pull U) ((0 : Pt (Torus L)), ij) = hol U (x, ij) := by
  simp only [hol, pull_transT, zero_add]
  rw [add_comm (unit ij.1.1) x, add_comm (unit ij.1.2) x]

/-- The translation invariance of `μ_m` (13:255): `E ρ(U(x, ij)) = E ρ(U(0, ij))`. -/
theorem integral_rho_shift {μ : Measure (Field (Torus L) (SU N))}
    (hμ : ∀ Θ : Sym (Torus L), μ.map (fun U : Field (Torus L) (SU N) => Θ.pull U) = μ) (x : Pt (Torus L))
    (ij : {ij : Dir × Dir // ij.1 < ij.2}) :
    ∫ U, rho (hol U (x, ij)) ∂μ = ∫ U, rho (hol U ((0 : Pt (Torus L)), ij)) ∂μ := by
  conv_rhs => rw [← hμ (transT x)]
  rw [integral_map (f := fun V : Field (Torus L) (SU N) => rho (hol V ((0 : Pt (Torus L)), ij)))
    (YMFlow.Lib.Resolvent.continuous_pull (N := N) _).aemeasurable
    (YMFlow.Lib.Taylor.continuous_rho.comp (YMFlow.Lib.Misc.continuous_hol _)).aestronglyMeasurable]
  simp only [hol_pull_transT]

/-- `E_m[F]` for `F = ρ(U(0, ij))` (M1 `expM`, the periodic extension). -/
theorem expM_wil {K : Construction N ε} (Fl : Flow K) (m : ℕ) (hm : Fl.Def m)
    (ij : {ij : Dir × Dir // ij.1 < ij.2}) :
    expM Fl m hm (wilsonCoverTerm (((0 : Pt ℤ), ij) : Plaq ℤ)) =
      ∫ U, rho (hol U ((0 : Pt (Torus (Fl.side m))), ij)) ∂(Fl.law m hm) := by
  unfold expM
  congr 1
  funext U
  simp only [wilsonCoverTerm, hol, periodic, projLink, zero_add, YMFlow.Lib.Misc.proj_unit]
  have h0 : proj (Fl.side m) (0 : Pt ℤ) = 0 := by funext i; simp [proj]
  rw [h0]

/-- **p.local with `q = 1`** for `ρ(U(0, ij))` (13:257): `E_m ρ(U(p)) ≤ (d/2) curlCov(C_m,p,p)/α + C/α²`. -/
theorem plocal_orient {K : Construction N ε} (hLE : M2.LocalExp.Stmt N ε K) (hF2 : F2Fact N)
    {θ : ℝ} (hθ : K.IsTwoLoopNumber θ) (ij : {ij : Dir × Dir // ij.1 < ij.2}) {Cx : ℝ} (hCx : 0 < Cx) :
    ∃ C : ℝ, ∀ βss : ℝ, ExitLevels K θ Cx βss fun Fl m hm => 0 < N →
      (∀ (l : ℕ) (es : Fin l → Link ℤ), (covMat (N := N) (Cm K.params m) es).PosSemidef) →
      ∫ U, rho (hol U ((0 : Pt (Torus (Fl.side m))), ij)) ∂(Fl.law m hm) ≤
        (Fintype.card (LieIdx N) : ℝ) * curlCov (Cm K.params m) ((0 : Pt ℤ), ij) ((0 : Pt ℤ), ij) / 2 *
          (Fl.βs m)⁻¹ + C * (Fl.βs m ^ 2)⁻¹ := by
  set p : Plaq ℤ := ((0 : Pt ℤ), ij)
  set X := Finset.univ.image p.links
  obtain ⟨f, -, hf0, hf1, -, hB⟩ := hLE.1.2 θ hθ 1 (wilsonCoverTerm p) X
    (YMFlow.Lib.OneStep.dependsOn_wilsonCoverTerm p) (YMFlow.Lib.OneStep.isCk_wil p) (YMFlow.Lib.OneStep.gauge_wilsonCoverTerm p)
  obtain ⟨C, hC⟩ := hB Cx hCx
  refine ⟨C, fun βss δ j βbar hEx β hβ M hM Fl hFl m hmM => ?_⟩
  obtain ⟨hm, -, hb⟩ := hC βss δ j βbar hEx β hβ M hM Fl hFl m hmM
  refine ⟨hm, fun hN hpsd => ?_⟩
  rw [expM_wil] at hb
  have h0 : f m 0 = 0 := by
    rw [hf0]
    simp only [wilsonCoverTerm, hol, Pi.one_apply, mul_one, inv_one]
    exact YMFlow.Lib.Misc.rho_one hN
  have h1 : f m 1 = (Fintype.card (LieIdx N) : ℝ) * curlCov (Cm K.params m) p p / 2 := by
    rw [hf1 le_rfl m]
    unfold gaussLeading
    rw [hF2 (covKernel (Kseq K.params m).transInv) X (covX_psd hpsd X) hpsd p
      (fun s => Finset.mem_image_of_mem _ (Finset.mem_univ s))]
    rw [show ((Nat.factorial 2 : ℕ) : ℝ) = 2 by norm_num]
    rfl
  rw [Finset.sum_range_succ, Finset.sum_range_one, h0, h1] at hb
  have hb' := (abs_le.mp hb).2
  have e1 : Fl.βs m ^ (-((1 : ℕ) : ℤ)) = (Fl.βs m)⁻¹ := by simp
  have e2 : Fl.βs m ^ (-(((1 : ℕ) : ℤ) + 1)) = (Fl.βs m ^ 2)⁻¹ := by
    rw [show -(((1 : ℕ) : ℤ) + 1) = -((2 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast]
  rw [e1, e2] at hb'
  linarith

/-- The arithmetic of Step 1: `dE ≤ 2αP`, `P ≤ (d/2)c/α + C/α²`, `C ≤ C_s`, `d ≥ 1` give `E ≤ c + 2C_s/α`. -/
theorem step1_arith {d E P c C Cs α : ℝ} (hd : 1 ≤ d) (hα : 1 ≤ α) (hE : d * E ≤ 2 * α * P)
    (hP : P ≤ d * c / 2 * α⁻¹ + C * (α ^ 2)⁻¹) (hC : C ≤ Cs) (hCs : 0 ≤ Cs) : E ≤ c + 2 * Cs * α⁻¹ := by
  have hα0 : 0 < α := by linarith
  have h1 : 2 * α * P ≤ d * c + 2 * C * α⁻¹ := by
    have := mul_le_mul_of_nonneg_left hP (by positivity : (0 : ℝ) ≤ 2 * α)
    have e : 2 * α * (d * c / 2 * α⁻¹ + C * (α ^ 2)⁻¹) = d * c + 2 * C * α⁻¹ := by
      field_simp
    linarith
  have h2 : 2 * C * α⁻¹ ≤ 2 * Cs * α⁻¹ := by gcongr
  have h3 : d * E ≤ d * c + 2 * Cs * α⁻¹ := by linarith
  have h4 : 2 * Cs * α⁻¹ ≤ d * (2 * Cs * α⁻¹) := le_mul_of_one_le_left (by positivity) hd
  have h5 : d * E ≤ d * (c + 2 * Cs * α⁻¹) := by nlinarith
  exact le_of_mul_le_mul_left h5 (by linarith)

/-- **Step 1** (13:257) from p.local, M1 Commutant, x.sixth (`TreeClaims`), M1 Hinv and the two requested facts. -/
theorem step1_of {K : Construction N ε} (hLE : M2.LocalExp.Stmt N ε K) (hF2 : F2Fact N)
    (hCom : Commutant.Stmt N) (hT : Sixth.TreeClaims N) (hHinv : Hinv.Stmt N ε K) : Step1Fact K := by
  intro θ hθ Cx hCx
  choose Cij hCij using fun ij => plocal_orient hLE hF2 hθ ij hCx
  set Cs : ℝ := ∑ ij, |Cij ij|
  have hCs : 0 ≤ Cs := Finset.sum_nonneg fun ij _ => abs_nonneg _
  refine ⟨2 * Cs, by positivity, fun βss δ j βbar hEx β hβ M hM Fl hFl m hmM => ?_⟩
  obtain ⟨hm, -⟩ := hCij ⟨((0 : Dir), (1 : Dir)), by decide⟩ βss δ j βbar hEx β hβ M hM Fl hFl m hmM
  refine ⟨hm, fun hα hpsd z r hr hL q hq a => ?_⟩
  have hN : 0 < N := by
    rcases Nat.eq_zero_or_pos N with h | h
    · exact (lieIdx_isEmpty h).elim a
    · exact h
  obtain ⟨_, hb⟩ := hCij q.2 βss δ j βbar hEx β hβ M hM Fl hFl m hmM
  have hP := hb hN hpsd
  have hB := hHinv.2 Fl m hm
  haveI := YMFlow.Lib.Misc.isProbabilityMeasure_law Fl m hm
  have hE := card_mul_integral_sq_le hCom hT hB.1 (z := z) hr hL (zero_le_one.trans hα) hq
    (YMFlow.Lib.Graphs.continuous_rootedPlaq _ _ _ _)
    (YMFlow.Lib.Taylor.continuous_rho.comp (YMFlow.Lib.Misc.continuous_hol _)) a
  have hsh := integral_rho_shift hB.2.1 (z + proj (Fl.side m) q.1) q.2
  have hcc : curlCov (Cm K.params m) ((0 : Pt ℤ), q.2) ((0 : Pt ℤ), q.2) =
      lieInner (testField q (lieBasis N a)) ((Cm K.params m).act (testField q (lieBasis N a))) := by
    rw [lieInner_testField_act]
    exact (curlCov_shift _ q).symm
  have hd : (1 : ℝ) ≤ Fintype.card (LieIdx N) := by
    have : 0 < Fintype.card (LieIdx N) := Fintype.card_pos_iff.mpr ⟨a⟩
    exact_mod_cast this
  have hCle : Cij q.2 ≤ Cs :=
    (le_abs_self _).trans (Finset.single_le_sum (fun ij _ => abs_nonneg (Cij ij)) (Finset.mem_univ q.2))
  rw [hcc] at hP
  have hE' : (Fintype.card (LieIdx N) : ℝ) * ∫ U, Zq (Fl.βs m) z r q a U ^ 2 ∂(Fl.law m hm) ≤
      2 * Fl.βs m * ∫ U, rho (hol U ((0 : Pt (Torus (Fl.side m))), q.2)) ∂(Fl.law m hm) := by
    rw [← hsh]
    exact hE
  have := step1_arith hd hα hE' hP hCle hCs
  linarith

end YMFlow.M456.Proofs.MovingMoments
