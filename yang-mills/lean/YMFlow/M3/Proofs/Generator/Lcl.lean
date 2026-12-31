module

public import YMFlow.M3.Proofs.Generator.Pcl

/-!
# l.generator, helper: the local letters of the ring and the class of `𝒩₊`

Multiplication by a local covariant kernel keeps the classes (l.compositions); so does multiplication by the products
of such kernels, in particular by `a = 𝒟∘⁺(1,-𝓘)` and by the local vertex `𝒟`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.Generator

open YMFlow YMFlow.M3 YMFlow.Lib.Ward YMFlow.Lib.Taylor YMFlow.Lib.Resolvent

section Letters

variable {N b : ℕ} [hb : Fact (1 ≤ b)] {X : Lie N} {κ κ₀ κ₁ : JSpace}

/-- The left product with `x` and the right product with `x*` keep the classes. -/
def Lc (X : Lie N) (b : ℕ) [Fact (1 ≤ b)] (κ κ₀ : JSpace) (x : Om (wL N b)) : Prop :=
  ∀ (κ' : JSpace) (a : ℤ), (∀ y, RG X b κ₀ κ' a y → RG X b κ κ' a fun R => x * y R) ∧
    ∀ y, RG X b κ' κ₀ a y → RG X b κ' κ a fun R => y R * x.st

theorem Lc.mul {x y : Om (wL N b)} (hx : Lc X b κ κ₀ x) (hy : Lc X b κ₀ κ₁ y) : Lc X b κ κ₁ (x * y) := fun κ' a =>
  ⟨fun z hz => ((hx κ' a).1 _ ((hy κ' a).1 z hz)).congr fun _ _ => mul_assoc _ _ _,
    fun z hz => ((hx κ' a).2 _ ((hy κ' a).2 z hz)).congr fun _ _ => by rw [Om.st_mul, mul_assoc]⟩

theorem Lc.add {x y : Om (wL N b)} (hx : Lc X b κ κ₀ x) (hy : Lc X b κ κ₀ y) : Lc X b κ κ₀ (x + y) := fun κ' a =>
  ⟨fun z hz => (((hx κ' a).1 z hz).add ((hy κ' a).1 z hz)).congr fun _ _ => add_mul _ _ _,
    fun z hz => (((hx κ' a).2 z hz).add ((hy κ' a).2 z hz)).congr fun _ _ => by rw [Om.st_add, mul_add]⟩

theorem Lc.sub {x y : Om (wL N b)} (hx : Lc X b κ κ₀ x) (hy : Lc X b κ κ₀ y) : Lc X b κ κ₀ (x - y) := fun κ' a =>
  ⟨fun z hz => (((hx κ' a).1 z hz).sub ((hy κ' a).1 z hz)).congr fun _ _ => sub_mul _ _ _,
    fun z hz => (((hx κ' a).2 z hz).sub ((hy κ' a).2 z hz)).congr fun _ _ => by rw [Om.st_sub, mul_sub]⟩

/-- A local element is in every class. -/
theorem Lc.rep {F : TKer N κ.Ty κ₀.Ty} (hF : LT b κ κ₀ F) (h : Lc X b κ κ₀ (oL b κ κ₀ F)) (a : ℤ) :
    Rep X b κ κ₀ a fun _ => F := by
  have h1 := rep_em (N := N) (X := X) (a := a) (κ := κ₀) (κ' := κ₀) (b := b) id (fun _ => rfl) (fun _ _ => rfl) hb.1
  refine ((h κ₀ a).1 _ h1.rg).rep (fun R _ => hF.gt) fun R hR => ?_
  rw [oLG_mul hF (h1.gt hR), mul_em]; rfl

variable (hC : Compositions.Stmt N) (hX : ‖X‖ = 1)
include hC hX

theorem Jk.lc {J : TKer N κ.Ty κ₀.Ty} (h : Jk X b κ κ₀ J) : Lc X b κ κ₀ (oL b κ κ₀ J) := fun _ _ =>
  ⟨fun _ hy => hy.l hC hX h, fun _ hy => hy.r hC hX h⟩

theorem Jk.lcs {J : TKer N κ.Ty κ₀.Ty} (h : Jk X b κ κ₀ J) : Lc X b κ₀ κ (oL b κ κ₀ J).st := by
  rw [st_oL h.lt]; exact (h.adj hb.1).lc hC hX

end Letters

variable {N : ℕ} {ε : ℝ} {K : Construction N ε} {q : ℕ} {Fd : M2.PertFlow K q} {J : JointData N} {X : Lie N}

theorem rZ_jk : Jk X K.b .fineP .coarseP (em (coarseZ K.b) : TKer N (Pt ℤ) (Pt ℤ)) := jk_cz (fact_b K).1

section Facts

variable (hJo : Joint.Stmt N ε K) (hC : Compositions.Stmt N) (hS : Scaling.Stmt N ε K) (hq : 2 ≤ q) (hX : ‖X‖ = 1)
  (hV : J.Valid K (Fd.Winf 0) X)
include hJo hS hq hX hV

/-- `𝒟∘⁺ = S∘𝒟_f*`. -/
theorem oL_Dp' : oL K.b .fineP .fineL (DcircPlus K X J.So) =
    oL K.b .fineP .fineP J.So * (oL K.b .fineL .fineP (Dker0 (fineX K.b X))).st := by
  have P := mk_PF hJo hS hq hX hV
  have g := P.grel
  rw [oL_Dp P.lf, ← mul_assoc, mul_sub, ← mul_assoc, g.SRs, zero_mul, sub_zero, g.Sp]

include hC

theorem lc_aK : Lc X K.b .fineP .joint (oL K.b .fineP .joint (aK K X J)) := by
  have hb : 1 ≤ K.b := (fact_b K).1
  have h1 : Lc X K.b .fineP .fineL (oL K.b .fineP .fineL (DcircPlus K X J.So)) := by
    rw [oL_Dp' hJo hS hq hX hV]
    exact ((jk_So hJo hS hq hX hV).lc hC hX).mul ((jk_Df hb).lcs hC hX)
  rw [oL_aK (mk_PF hJo hS hq hX hV)]
  exact (h1.mul ((jk_iF hb).lcs hC hX)).sub ((h1.mul ((jk_I hb hV.2).lc hC hX)).mul ((jk_iC hb).lcs hC hX))

theorem lc_Db : Lc X K.b .joint .fineP (oL K.b .joint .fineP (Db K X)) := by
  have hb : 1 ≤ K.b := (fact_b K).1
  rw [oL_Db (mk_PF hJo hS hq hX hV)]
  exact (((jk_iF hb).lc hC hX).mul ((jk_Df hb).lc hC hX)).add
    (((jk_iC hb).lc hC hX).mul (((D_jk X K.b).lc hC hX).mul ((rZ_jk (K := K)).lcs hC hX)))

omit hC in
theorem Np_eq {R : ℝ} (hR : 2 ≤ R) : oG K.b .fineP .joint (J.pairPlus K X R).2 = oG K.b .fineP .joint (aK K X J) +
    oL K.b .fineP .coarseP (Itilde0 K X J.So J.Go J.I) * oG K.b .coarseP .coarseL ((J.Sc R).mul (Dker0 X).adj) *
      (rC N K.b).st := by
  have P := mk_PF hJo hS hq hX hV
  have l := P.lf
  have gN := (cls_Nc hS hq hX hV).gt hR
  have e1 : (J.pairPlus K X R).2 = aK K X J + TKer.jrow 0 ((Itilde0 K X J.So J.Go J.I).mul ((J.Sc R).mul (Dker0 X).adj)) := by
    funext n s e
    rcases e with e | e
    · exact (add_zero _).symm
    · rfl
  have g0 : GT K.b .fineP .fineL (0 : TKer N (Pt ℤ) (Link ℤ)) := gt_zero
  have e2 : oG K.b .fineP .fineL (0 : TKer N (Pt ℤ) (Link ℤ)) = 0 := oG_zero
  rw [e1, oG_add l.aK.gt (gt_jrow g0 (l.I0.mul_gt gN)), oG_jrow g0 (l.I0.mul_gt gN), e2, zero_mul,
    zero_add, ← oLG_mul l.I0 gN]

/-- **The class of `𝒩₊`.** -/
theorem cls_Np : Rep X K.b .fineP .joint 1 fun R => (J.pairPlus K X R).2 := by
  have hb : 1 ≤ K.b := (fact_b K).1
  have P := mk_PF hJo hS hq hX hV
  have h1 := ((lc_aK hJo hC hS hq hX hV).rep P.lf.aK 1).rg
  have h2 := (((cls_Nc hS hq hX hV).rg.l hC hX (jk_I0 hJo hq hX hV).1).r hC hX (jk_iC hb))
  exact (h1.add h2).rep (fun R hR => (mk_pairs hJo hq hX hV hR).2.gN) fun R hR => Np_eq hJo hS hq hX hV hR

end Facts

end YMFlow.M3.Proofs.Generator
