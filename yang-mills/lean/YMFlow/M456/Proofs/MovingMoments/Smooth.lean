module

public import YMFlow.M456.Statements.Common
public import YMFlow.Lib.Haar.Haar04
public import YMFlow.Lib.SUChart.SUChart02
public import YMFlow.Lib.SUChart.SUChart06
public import YMFlow.Lib.Graphs.XR1

/-!
# l.movingmoments: smoothness of the rooted variables and of the field `𝖵`

A map of the field to `SU(N)` is *matrix smooth* if it is a smooth function of the matrices of the links
(`MatSmooth`). Products, inverses, the products along paths, the tree gauge of a cube (M1
`torusTreeGauge`), the rooted field `U^♮` and its holonomies are matrix smooth. A smooth real function of
a matrix smooth map is smooth in the sense of Subsection s.hs (`HS.IsSmooth`, 02:110): so are
`F_{p,ξ}` (`Fpxi`, 13:219) and the components of `Ad_{g_U(x)}^{-1} F` (the field `𝖵` of 13:264).
-/

@[expose] public section

noncomputable section

open scoped Matrix.Norms.Frobenius ContDiff

namespace YMFlow.M456.Proofs.MovingMoments

open YMFlow YMFlow.Lib.SUChart

variable {N : ℕ}

section General

variable {ι : Type} [Fintype ι]

/-- `F(U)` is a smooth function of the matrices of the links of `U`. -/
def MatSmooth (F : (ι → SU N) → SU N) : Prop :=
  ∃ G : (ι → Mat N) → Mat N, ContDiff ℝ ∞ G ∧ ∀ U, ((F U : SU N) : Mat N) = G (cf U)

theorem matSmooth_const (V : SU N) : MatSmooth (fun _ : ι → SU N => V) :=
  ⟨fun _ => (V : Mat N), contDiff_const, fun _ => rfl⟩

theorem matSmooth_eval (e : ι) : MatSmooth (fun U : ι → SU N => U e) :=
  ⟨fun M => M e, contDiff_apply ℝ (Mat N) e, fun _ => rfl⟩

theorem matSmooth_mul {F F' : (ι → SU N) → SU N} (h : MatSmooth F) (h' : MatSmooth F') :
    MatSmooth (fun U => F U * F' U) := by
  obtain ⟨G, hG, hF⟩ := h
  obtain ⟨G', hG', hF'⟩ := h'
  exact ⟨fun M => G M * G' M, hG.mul hG', fun U => by
    show ((F U * F' U : SU N) : Mat N) = G (cf U) * G' (cf U)
    rw [← hF, ← hF']
    rfl⟩

/-- The conjugate transpose as a real continuous linear map. -/
def starML (N : ℕ) : Mat N →L[ℝ] Mat N :=
  LinearMap.toContinuousLinearMap
    { toFun := star
      map_add' := star_add
      map_smul' := fun r M => by rw [star_smul, star_trivial]; rfl }

theorem matSmooth_inv {F : (ι → SU N) → SU N} (h : MatSmooth F) : MatSmooth (fun U => (F U)⁻¹) := by
  obtain ⟨G, hG, hF⟩ := h
  exact ⟨fun M => starML N (G M), (starML N).contDiff.comp hG, fun U => by rw [coe_inv_SU, hF]; rfl⟩

theorem matSmooth_ite {F F' : (ι → SU N) → SU N} (P : Prop) [Decidable P] (h : MatSmooth F)
    (h' : MatSmooth F') : MatSmooth (fun U => if P then F U else F' U) := by
  by_cases hP : P
  · simpa only [hP, if_true] using h
  · simpa only [hP, if_false] using h'

theorem MatSmooth.continuous {F : (ι → SU N) → SU N} (h : MatSmooth F) : Continuous F := by
  obtain ⟨G, hG, hF⟩ := h
  apply continuous_induced_rng.mpr
  have : (fun U => ((F U : SU N) : Mat N)) = fun U => G (cf U) := funext hF
  change Continuous (fun U => ((F U : SU N) : Mat N))
  rw [this]
  exact hG.continuous.comp continuous_cf

/-- A smooth real function of a matrix smooth map is smooth (02:110). -/
theorem isSmooth_of_matSmooth {F : (ι → SU N) → SU N} (h : MatSmooth F) {φ : Mat N → ℝ}
    (hφ : ContDiff ℝ ∞ φ) : HS.IsSmooth (fun U => φ (F U : Mat N)) := by
  obtain ⟨G, hG, hF⟩ := h
  intro U
  have : (fun a : ι → Lie N => φ (F (HS.expMul a U) : Mat N)) =
      fun a => φ (G (cf (HS.expMul a U))) := by
    funext a
    rw [hF]
  rw [this]
  exact (hφ.comp (hG.comp (YMFlow.Lib.Haar.contDiff_cf_expMul U))).contDiffAt

end General

/-! ## Products along paths, the tree gauge, the rooted field -/

section Lattice

variable {L : ℕ+}

theorem matSmooth_segPos (p : Pt (Torus L)) (i : Dir) (k : ℕ) :
    MatSmooth (fun U : Field (Torus L) (SU N) => segPos U p i k) := by
  induction k with
  | zero => exact matSmooth_const 1
  | succ k ih => exact matSmooth_mul ih (matSmooth_eval _)

theorem matSmooth_segNeg (p : Pt (Torus L)) (i : Dir) (k : ℕ) :
    MatSmooth (fun U : Field (Torus L) (SU N) => segNeg U p i k) := by
  induction k with
  | zero => exact matSmooth_const 1
  | succ k ih => exact matSmooth_mul ih (matSmooth_inv (matSmooth_eval _))

theorem matSmooth_segProd (p : Pt (Torus L)) (i : Dir) (t : ℤ) :
    MatSmooth (fun U : Field (Torus L) (SU N) => segProd U p i t) := by
  unfold segProd
  exact matSmooth_ite _ (matSmooth_segPos _ _ _) (matSmooth_segNeg _ _ _)

theorem matSmooth_pathProd (o : Pt (Torus L)) (z : Pt ℤ) :
    MatSmooth (fun U : Field (Torus L) (SU N) => pathProd U o z) := by
  unfold pathProd
  exact matSmooth_mul (matSmooth_mul (matSmooth_mul (matSmooth_segProd _ _ _) (matSmooth_segProd _ _ _))
    (matSmooth_segProd _ _ _)) (matSmooth_segProd _ _ _)

theorem matSmooth_treeGauge (o : Pt (Torus L)) (R : ℕ) (x : Pt (Torus L)) :
    MatSmooth (fun U : Field (Torus L) (SU N) => torusTreeGauge o R U x) := by
  unfold torusTreeGauge
  exact matSmooth_ite _ (matSmooth_pathProd _ _) (matSmooth_const 1)

theorem matSmooth_rootedField (o : Pt (Torus L)) (R : ℕ) (e : Link (Torus L)) :
    MatSmooth (fun U : Field (Torus L) (SU N) => rootedField o R U e) := by
  unfold rootedField gaugeAct
  exact matSmooth_mul (matSmooth_mul (matSmooth_treeGauge _ _ _) (matSmooth_eval _))
    (matSmooth_inv (matSmooth_treeGauge _ _ _))

theorem matSmooth_hol_rooted (o : Pt (Torus L)) (R : ℕ) (p : Plaq (Torus L)) :
    MatSmooth (fun U : Field (Torus L) (SU N) => hol (rootedField o R U) p) := by
  unfold hol
  exact matSmooth_mul (matSmooth_mul (matSmooth_mul (matSmooth_rootedField _ _ _)
    (matSmooth_rootedField _ _ _)) (matSmooth_inv (matSmooth_rootedField _ _ _)))
    (matSmooth_inv (matSmooth_rootedField _ _ _))

/-- `F_{p,ξ}` is smooth (13:219). -/
theorem isSmooth_Fpxi (o : Pt (Torus L)) (R : ℕ) (p : Plaq (Torus L)) (ξ : Lie N) :
    HS.IsSmooth (Fpxi o R p ξ) := by
  have h := isSmooth_of_matSmooth (matSmooth_hol_rooted o R p)
    (φ := fun M => inner ℝ ξ (skewL N M)) ((innerSL ℝ ξ).contDiff.comp (skewL N).contDiff)
  have e : Fpxi o R p ξ = fun U => inner ℝ ξ (skewL N (hol (rootedField o R U) p : Mat N)) := by
    funext U
    rw [Fpxi, real_inner_comm]
    rfl
  rw [e]
  exact h

/-- `⟨Z_p, ξ⟩ = α^{1/2} F_{p,ξ}`. -/
theorem inner_rootedPlaq (α : ℝ) (o : Pt (Torus L)) (R : ℕ) (U : Field (Torus L) (SU N))
    (p : Plaq (Torus L)) (ξ : Lie N) :
    inner ℝ (rootedPlaq α o R U p) ξ = Real.sqrt α * Fpxi o R p ξ U := by
  rw [rootedPlaq, inner_smul_left, Fpxi]
  rfl

/-- The coordinates of the rooted plaquette variables are smooth. -/
theorem isSmooth_rootedPlaq (α : ℝ) (o : Pt (Torus L)) (R : ℕ) (p : Plaq (Torus L)) (ξ : Lie N) :
    HS.IsSmooth (fun U => inner ℝ (rootedPlaq α o R U p) ξ) := by
  simp only [inner_rootedPlaq]
  exact YMFlow.Lib.Haar.isSmooth_mul (YMFlow.Lib.Haar.isSmooth_const _) (isSmooth_Fpxi o R p ξ)

/-- `Ad_V^{-1} X = pr(V^* X V)`. -/
theorem adSU_inv_eq (V : SU N) (X : Lie N) :
    adSU V⁻¹ X = skewL N (star (V : Mat N) * X.mat * (V : Mat N)) := by
  apply Subtype.ext
  have hm : star (V : Mat N) * X.mat * (V : Mat N) ∈ lieSub N := by
    have := (adSU V⁻¹ X).2
    simpa [adSU, coe_inv_SU] using this
  change (adSU V⁻¹ X).mat = (skewL N _).mat
  rw [skewL_of_mem hm]
  simp [adSU, coe_inv_SU, Lie.mat]

/-- The coordinates of `Ad_{g_U(x)}^{-1} F` are smooth (13:264). -/
theorem isSmooth_adTree (o : Pt (Torus L)) (R : ℕ) (x : Pt (Torus L)) (F ξ : Lie N) :
    HS.IsSmooth (fun U : Field (Torus L) (SU N) => inner ℝ (adSU (torusTreeGauge o R U x)⁻¹ F) ξ) := by
  have hφ : ContDiff ℝ ∞ (fun M : Mat N => inner ℝ (skewL N (star M * F.mat * M)) ξ) := by
    have h1 : ContDiff ℝ ∞ (fun M : Mat N => star M * F.mat * M) :=
      ((starML N).contDiff.mul contDiff_const).mul contDiff_id
    have h2 : ContDiff ℝ ∞ (fun X : Lie N => inner ℝ X ξ) := by
      have : (fun X : Lie N => inner ℝ X ξ) = fun X => inner ℝ ξ X := by
        funext X; exact real_inner_comm _ _
      rw [this]
      exact (innerSL ℝ ξ).contDiff
    exact h2.comp ((skewL N).contDiff.comp h1)
  have h := isSmooth_of_matSmooth (matSmooth_treeGauge o R x) hφ
  simp only [adSU_inv_eq]
  exact h

end Lattice

end YMFlow.M456.Proofs.MovingMoments
