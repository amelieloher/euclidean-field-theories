module

public import SigmaModel.Proofs.Obs.Isometry.Algebra

/-!
# Algebra of positive completion (Isometry, L986–L1011)

For absolutely summable kernels the formulas for M and N follow from a
factorization of the defect on the coarse edge space.
-/

public section

namespace SigmaModel.ObsIsometry

open ObsFold

local infixr:75 " ⬝ " => kerMul
local postfix:max "ᵀ" => kerT

noncomputable section

/-- The Gram of a product, with all associations justified by absolute sums. -/
theorem gram_product {X Y Z : Type} {A : X → Y → ℝ} {B : Y → Z → ℝ}
    (hA : AbsBound A) (hB : AbsBound B) :
    (A ⬝ B)ᵀ ⬝ (A ⬝ B) = Bᵀ ⬝ ((Aᵀ ⬝ A) ⬝ B) := by
  rw [transpose_mul, kerMul_assoc hB.transpose hA.transpose (hA.mul hB).2,
    ← kerMul_assoc hA.transpose hA hB]

theorem sandwich_sub {X Y : Type} {A : X → Y → ℝ} {B C : Y → Y → ℝ}
    (hA : AbsBound A) (hB : AbsBound B) (hC : AbsBound C) :
    A ⬝ ((B - C) ⬝ Aᵀ) = A ⬝ (B ⬝ Aᵀ) - A ⬝ (C ⬝ Aᵀ) := by
  rw [kernel_sub_mul hB hC hA.transpose,
    kernel_mul_sub hA (hB.mul hA.transpose).2 (hC.mul hA.transpose).2]

/-- A tall matrix and the inverse of its Gram define a self-adjoint projection. -/
theorem range_projection {X Y : Type} {A : X → Y → ℝ} {J : Y → Y → ℝ}
    (hA : AbsBound A) (hJ : AbsBound J) (hs : Jᵀ = J)
    (hInv : J ⬝ (Aᵀ ⬝ A) = kerOne) :
    let S := A ⬝ (J ⬝ Aᵀ)
    Sᵀ = S ∧ S ⬝ S = S ∧ S ⬝ A = A := by
  let B := Aᵀ ⬝ A
  let S := A ⬝ (J ⬝ Aᵀ)
  have hB : AbsBound B := (hA.transpose.mul hA).2
  have hJA := (hJ.mul hA.transpose).2
  have hS : AbsBound S := (hA.mul hJA).2
  have hsS : Sᵀ = S := by
    dsimp only [S]
    rw [transpose_mul, transpose_mul, transpose_transpose, hs,
      kerMul_assoc hA hJ hA.transpose]
  have hSA : S ⬝ A = A := by
    dsimp only [S]
    rw [kerMul_assoc hA hJA hA, kerMul_assoc hJ hA.transpose hA, hInv,
      kerMul_one_right]
  refine ⟨hsS, ?_, hSA⟩
  change S ⬝ (A ⬝ (J ⬝ Aᵀ)) = S
  rw [← kerMul_assoc hS hA hJA, hSA]

theorem complement_gram {X : Type} {S : X → X → ℝ} (hS : AbsBound S)
    (hs : Sᵀ = S) (hp : S ⬝ S = S) :
    (kerOne - S)ᵀ ⬝ (kerOne - S) = kerOne - S := by
  have h : (kerOne - S)ᵀ = kerOne - S := by
    funext x y
    change kerOne y x - S y x = kerOne x y - S x y
    rw [show kerOne y x = kerOne x y from congrFun (congrFun transpose_one x) y,
      show S y x = S x y from congrFun (congrFun hs x) y]
  rw [h, kernel_sub_mul absBound_one hS (abs_sub absBound_one hS),
    kerMul_one_left, kernel_mul_sub hS absBound_one hS, kerMul_one_right, hp, sub_self,
    sub_zero]

/-- The data and identities used in the algebraic portion of the proof, with separate
types for fine and coarse edges, sites, rows and plaquettes. -/
structure CompletionData (E E' X X' R R' H : Type) where
  A : R → E → ℝ
  A' : R' → E' → ℝ
  I : E → E → ℝ
  I' : E' → E' → ℝ
  T : E → E' → ℝ
  D : E → X → ℝ
  D' : E' → X' → ℝ
  P : X → X' → ℝ
  Q : X' → X → ℝ
  F : H → E' → ℝ
  absA : AbsBound A
  absA' : AbsBound A'
  absI : AbsBound I
  absI' : AbsBound I'
  absT : AbsBound T
  absD : AbsBound D
  absD' : AbsBound D'
  absP : AbsBound P
  absQ : AbsBound Q
  absF : AbsBound F
  symmI : Iᵀ = I
  symmI' : I'ᵀ = I'
  inv : I ⬝ (Aᵀ ⬝ A) = kerOne
  inv' : I' ⬝ (A'ᵀ ⬝ A') = kerOne
  edge : Tᵀ ⬝ D = D' ⬝ Q
  edge' : T ⬝ ((A'ᵀ ⬝ A') ⬝ D') = (Aᵀ ⬝ A) ⬝ (D ⬝ P)
  defect : Fᵀ ⬝ F = I' - (Tᵀ ⬝ (I ⬝ T)) - (D' ⬝ D'ᵀ)
  curl : F ⬝ ((A'ᵀ ⬝ A') ⬝ D') = 0

namespace CompletionData

variable {E E' X X' R R' H : Type} (d : CompletionData E E' X X' R R' H)

@[expose] def B : E → E → ℝ := d.Aᵀ ⬝ d.A
@[expose] def B' : E' → E' → ℝ := d.A'ᵀ ⬝ d.A'
@[expose] def S : R' → R' → ℝ := d.A' ⬝ (d.I' ⬝ d.A'ᵀ)
@[expose] def Mf : R → R' → ℝ := d.A ⬝ (d.I ⬝ (d.T ⬝ d.A'ᵀ))
@[expose] def Mc : X' → R' → ℝ := (d.A' ⬝ d.D')ᵀ
@[expose] def Ne : R' → R' → ℝ := kerOne - d.S
@[expose] def Np : H → R' → ℝ := d.F ⬝ d.A'ᵀ

theorem absB : AbsBound d.B := (d.absA.transpose.mul d.absA).2
theorem absB' : AbsBound d.B' := (d.absA'.transpose.mul d.absA').2
theorem absS : AbsBound d.S := (d.absA'.mul (d.absI'.mul d.absA'.transpose).2).2

theorem absMf : AbsBound d.Mf :=
  (d.absA.mul (d.absI.mul (d.absT.mul d.absA'.transpose).2).2).2
theorem absMc : AbsBound d.Mc := (d.absA'.mul d.absD').2.transpose
theorem absNe : AbsBound d.Ne := abs_sub absBound_one d.absS
theorem absNp : AbsBound d.Np := (d.absF.mul d.absA'.transpose).2

theorem projection : d.Sᵀ = d.S ∧ d.S ⬝ d.S = d.S ∧ d.S ⬝ d.A' = d.A' :=
  range_projection d.absA' d.absI' d.symmI' d.inv'

theorem gram_Mf : d.Mfᵀ ⬝ d.Mf =
    d.A' ⬝ ((d.Tᵀ ⬝ (d.I ⬝ d.T)) ⬝ d.A'ᵀ) := by
  let L := d.T ⬝ d.A'ᵀ
  have hL : AbsBound L := (d.absT.mul d.absA'.transpose).2
  have hIL := (d.absI.mul hL).2
  change (d.A ⬝ (d.I ⬝ L))ᵀ ⬝ (d.A ⬝ (d.I ⬝ L)) = _
  rw [gram_product d.absA hIL, transpose_mul, d.symmI]
  change (Lᵀ ⬝ d.I) ⬝ (d.B ⬝ (d.I ⬝ L)) = _
  rw [← kerMul_assoc d.absB d.absI hL,
    kerMul_assoc hL.transpose d.absI ((d.absB.mul d.absI).2.mul hL).2,
    ← kerMul_assoc d.absI (d.absB.mul d.absI).2 hL]
  have hI : d.I ⬝ d.B = kerOne := d.inv
  rw [← kerMul_assoc d.absI d.absB d.absI, hI, kerMul_one_left]
  dsimp only [L]
  rw [transpose_mul, transpose_transpose, kerMul_assoc d.absA' d.absT.transpose hIL]
  rw [← kerMul_assoc d.absI d.absT d.absA'.transpose,
    ← kerMul_assoc d.absT.transpose (d.absI.mul d.absT).2 d.absA'.transpose]

theorem gram_Mc : d.Mcᵀ ⬝ d.Mc = d.A' ⬝ ((d.D' ⬝ d.D'ᵀ) ⬝ d.A'ᵀ) := by
  dsimp only [Mc]
  rw [transpose_transpose, transpose_mul,
    kerMul_assoc d.absA' d.absD' (d.absD'.transpose.mul d.absA'.transpose).2,
    ← kerMul_assoc d.absD' d.absD'.transpose d.absA'.transpose]

theorem gram_Ne : d.Neᵀ ⬝ d.Ne = kerOne - d.S :=
  complement_gram d.absS d.projection.1 d.projection.2.1

theorem gram_Np : d.Npᵀ ⬝ d.Np =
    d.S - d.A' ⬝ ((d.Tᵀ ⬝ (d.I ⬝ d.T)) ⬝ d.A'ᵀ) -
      d.A' ⬝ ((d.D' ⬝ d.D'ᵀ) ⬝ d.A'ᵀ) := by
  dsimp only [Np]
  rw [gram_product d.absF d.absA'.transpose, transpose_transpose, d.defect]
  have h := (d.absT.transpose.mul (d.absI.mul d.absT).2).2
  have h' := (d.absD'.mul d.absD'.transpose).2
  rw [sandwich_sub d.absA' (abs_sub d.absI' h) h',
    sandwich_sub d.absA' d.absI' h]
  rfl

theorem isometry :
    (Sum.elim d.Mf d.Mc)ᵀ ⬝ Sum.elim d.Mf d.Mc +
      (Sum.elim d.Ne d.Np)ᵀ ⬝ Sum.elim d.Ne d.Np = kerOne := by
  rw [gram_sum d.absMf d.absMc, gram_sum d.absNe d.absNp,
    d.gram_Mf, d.gram_Mc, d.gram_Ne, d.gram_Np]
  abel

theorem fine_adjoint :
    d.Mfᵀ ⬝ (d.A ⬝ d.D) = (d.A' ⬝ d.D') ⬝ d.Q := by
  dsimp only [Mf]
  let L := d.T ⬝ d.A'ᵀ
  have hL := (d.absT.mul d.absA'.transpose).2
  change (d.A ⬝ (d.I ⬝ L))ᵀ ⬝ (d.A ⬝ d.D) = _
  rw [transpose_mul, transpose_mul, d.symmI,
    kerMul_assoc (hL.transpose.mul d.absI).2 d.absA.transpose (d.absA.mul d.absD).2,
    ← kerMul_assoc d.absA.transpose d.absA d.absD]
  change (Lᵀ ⬝ d.I) ⬝ (d.B ⬝ d.D) = _
  rw [kerMul_assoc hL.transpose d.absI (d.absB.mul d.absD).2,
    ← kerMul_assoc d.absI d.absB d.absD]
  change Lᵀ ⬝ ((d.I ⬝ d.B) ⬝ d.D) = _
  have hI : d.I ⬝ d.B = kerOne := d.inv
  rw [hI, kerMul_one_left]
  dsimp only [L]
  rw [transpose_mul, transpose_transpose, kerMul_assoc d.absA' d.absT.transpose d.absD,
    d.edge, ← kerMul_assoc d.absA' d.absD' d.absQ]

theorem fine_pred :
    d.Mf ⬝ (d.A' ⬝ d.D') = (d.A ⬝ d.D) ⬝ d.P := by
  dsimp only [Mf]
  have hL := (d.absT.mul d.absA'.transpose).2
  have hAD := (d.absA'.mul d.absD').2
  rw [kerMul_assoc d.absA (d.absI.mul hL).2 hAD,
    kerMul_assoc d.absI hL hAD,
    kerMul_assoc d.absT d.absA'.transpose hAD,
    ← kerMul_assoc d.absA'.transpose d.absA' d.absD', d.edge']
  change d.A ⬝ (d.I ⬝ (d.B ⬝ (d.D ⬝ d.P))) = _
  rw [← kerMul_assoc d.absI d.absB (d.absD.mul d.absP).2]
  have hI : d.I ⬝ d.B = kerOne := d.inv
  rw [hI, kerMul_one_left, ← kerMul_assoc d.absA d.absD d.absP]

theorem edge_zero : d.Ne ⬝ (d.A' ⬝ d.D') = 0 := by
  dsimp only [Ne]
  rw [kernel_sub_mul absBound_one d.absS (d.absA'.mul d.absD').2,
    kerMul_one_left, ← kerMul_assoc d.absS d.absA' d.absD', d.projection.2.2, sub_self]

theorem plaquette_zero : d.Np ⬝ (d.A' ⬝ d.D') = 0 := by
  dsimp only [Np]
  rw [kerMul_assoc d.absF d.absA'.transpose (d.absA'.mul d.absD').2,
    ← kerMul_assoc d.absA'.transpose d.absA' d.absD', d.curl]

end CompletionData

end

end SigmaModel.ObsIsometry
