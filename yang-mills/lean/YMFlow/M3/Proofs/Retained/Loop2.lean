module

public import YMFlow.M3.Proofs.Retained.Loop

/-!
# x.retained, stage C6: the one-loop energy at first order

`E1 G M x = tr(G S_x) - 2tr(M 𝒟_x)`: it does not depend on the pair for `x` on shell, and vanishes in gauge directions.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.Retained

open YMFlow.Lib.Ward VX

variable {F Gp Ff : Type} {v : VD F Gp} {f : Ff → F} {int : Gp → Prop} {G G' : Ff → Ff → T3} {M M' : {ψ // int ψ} → Ff → T3}

/-- The first derivative of twice the one-loop energy. -/
def E1 (v : VD F Gp) (f : Ff → F) (int : Gp → Prop) (G : Ff → Ff → T3) (M : {ψ // int ψ} → Ff → T3) (x : F → T3) : T3 :=
  tr (mm G (rF f (Sx v x))) - (tr (mm M (rH f int (Ex v x))) + tr (mm M (rH f int (Ex v x))))

/-- The second derivative of twice the one-loop energy, without the term `∂²𝒲`. -/
def E2 (v : VD F Gp) (f : Ff → F) (int : Gp → Prop) (G : Ff → Ff → T3) (M : {ψ // int ψ} → Ff → T3) (x y z : F → T3) : T3 :=
  tr (mm G (rF f fun a b => Vx v x y a b + Sx v z a b)) - tr (mm (mm (mm G (rF f (Sx v y))) G) (rF f (Sx v x))) -
    (tr (mm M (rH f int fun k φ => E2x v x y k φ + Ex v z k φ)) - tr (mm (mm (mm M (rH f int (Ex v y))) M) (rH f int (Ex v x))) +
      (tr (mm M (rH f int fun k φ => E2x v x y k φ + Ex v z k φ)) - tr (mm (mm (mm M (rH f int (Ex v y))) M) (rH f int (Ex v x)))))

/-- A block on the fine labels. -/
abbrev bF [LK.Wt (wO v f int)] (A : Ff → Ff → T3) (hA : LL (fun a => v.wF (f a)) (fun a => v.wF (f a)) A) : LK (wO v f int) :=
  bl Sum.inl_injective Sum.inl_injective A hA

/-- A block from the internal functions to the fine labels. -/
abbrev bH [LK.Wt (wO v f int)] (A : Ff → {ψ // int ψ} → T3)
    (hA : LL (fun a => v.wF (f a)) (fun ψ : {ψ // int ψ} => v.wG ψ.1) A) : LK (wO v f int) :=
  bl Sum.inl_injective Sum.inr_injective A hA

/-- A block from the fine labels to the internal functions. -/
abbrev bM [LK.Wt (wO v f int)] (A : {ψ // int ψ} → Ff → T3)
    (hA : LL (fun ψ : {ψ // int ψ} => v.wG ψ.1) (fun a => v.wF (f a)) A) : LK (wO v f int) :=
  bl Sum.inr_injective Sum.inl_injective A hA

/-- A block on the internal functions. -/
abbrev bG [LK.Wt (wO v f int)] (A : {ψ // int ψ} → {ψ // int ψ} → T3)
    (hA : LL (fun ψ : {ψ // int ψ} => v.wG ψ.1) (fun ψ : {ψ // int ψ} => v.wG ψ.1) A) : LK (wO v f int) :=
  bl Sum.inr_injective Sum.inr_injective A hA

namespace Loc

variable (h : Loc v f int)

include h

theorem wFf : IsWt fun a => v.wF (f a) := Lib.Ward.IsWt.comp h.ok.hF h.inj

theorem wGi : IsWt fun ψ : {ψ // int ψ} => v.wG ψ.1 := Lib.Ward.IsWt.comp h.ok.hG Subtype.val_injective

theorem K_r : LL (fun a => v.wF (f a)) (fun a => v.wF (f a)) (rF f v.K) := LL.res h.ok.K_ll f f

theorem D_r : LL (fun a => v.wF (f a)) (fun ψ : {ψ // int ψ} => v.wG ψ.1) (rH f int v.D) := LL.res h.ok.D_ll f Subtype.val

theorem dF {A : F → F → T3} (hA : DD v.wF v.wF A) : DD (fun a => v.wF (f a)) (fun a => v.wF (f a)) (rF f A) := by
  have := h; exact DD.res hA f f

theorem lF {A : F → F → T3} (hA : DD v.wF v.wF A) : LL (fun a => v.wF (f a)) (fun a => v.wF (f a)) (rF f A) := (h.dF hA).ll h.wFf h.wFf

theorem dH {A : F → Gp → T3} (hA : DD v.wF v.wG A) : DD (fun a => v.wF (f a)) (fun ψ : {ψ // int ψ} => v.wG ψ.1) (rH f int A) := by
  have := h; exact DD.res hA f Subtype.val

theorem lH {A : F → Gp → T3} (hA : DD v.wF v.wG A) : LL (fun a => v.wF (f a)) (fun ψ : {ψ // int ψ} => v.wG ψ.1) (rH f int A) :=
  (h.dH hA).ll h.wFf h.wGi

theorem dG {A : Gp → Gp → T3} (hA : DD v.wG v.wG A) :
    DD (fun ψ : {ψ // int ψ} => v.wG ψ.1) (fun ψ : {ψ // int ψ} => v.wG ψ.1) (rG int A) := by
  have := h; exact DD.res hA Subtype.val Subtype.val

theorem lG {A : Gp → Gp → T3} (hA : DD v.wG v.wG A) :
    LL (fun ψ : {ψ // int ψ} => v.wG ψ.1) (fun ψ : {ψ // int ψ} => v.wG ψ.1) (rG int A) := (h.dG hA).ll h.wGi h.wGi

section
variable [LK.Wt (wO v f int)]

theorem bFF {A B : Ff → Ff → T3} {hA : LL (fun a => v.wF (f a)) (fun a => v.wF (f a)) A} {hB : LL (fun a => v.wF (f a)) (fun a => v.wF (f a)) B} :
    bF (int := int) A hA * bF B hB = bF (mm A B) (hA.mm_ll h.wFf h.wFf h.wFf hB) := bl_mul _ _ _ rfl

theorem FH {A : Ff → Ff → T3} {B : Ff → {ψ // int ψ} → T3} {hA : LL (fun a => v.wF (f a)) (fun a => v.wF (f a)) A}
    {hB : LL (fun a => v.wF (f a)) (fun ψ : {ψ // int ψ} => v.wG ψ.1) B} :
    bF A hA * bH B hB = bH (mm A B) (hA.mm_ll h.wFf h.wFf h.wGi hB) := bl_mul _ _ _ rfl

theorem HM {A : Ff → {ψ // int ψ} → T3} {B : {ψ // int ψ} → Ff → T3}
    {hA : LL (fun a => v.wF (f a)) (fun ψ : {ψ // int ψ} => v.wG ψ.1) A}
    {hB : LL (fun ψ : {ψ // int ψ} => v.wG ψ.1) (fun a => v.wF (f a)) B} :
    bH A hA * bM B hB = bF (mm A B) (hA.mm_ll h.wFf h.wGi h.wFf hB) := bl_mul _ _ _ rfl

theorem MH {A : {ψ // int ψ} → Ff → T3} {B : Ff → {ψ // int ψ} → T3}
    {hA : LL (fun ψ : {ψ // int ψ} => v.wG ψ.1) (fun a => v.wF (f a)) A}
    {hB : LL (fun a => v.wF (f a)) (fun ψ : {ψ // int ψ} => v.wG ψ.1) B} :
    bM A hA * bH B hB = bG (mm A B) (hA.mm_ll h.wGi h.wFf h.wGi hB) := bl_mul _ _ _ rfl

theorem GM {A : {ψ // int ψ} → {ψ // int ψ} → T3} {B : {ψ // int ψ} → Ff → T3}
    {hA : LL (fun ψ : {ψ // int ψ} => v.wG ψ.1) (fun ψ : {ψ // int ψ} => v.wG ψ.1) A}
    {hB : LL (fun ψ : {ψ // int ψ} => v.wG ψ.1) (fun a => v.wF (f a)) B} :
    bG A hA * bM B hB = bM (mm A B) (hA.mm_ll h.wGi h.wGi h.wFf hB) := bl_mul _ _ _ rfl

theorem HG {A : Ff → {ψ // int ψ} → T3} {B : {ψ // int ψ} → {ψ // int ψ} → T3}
    {hA : LL (fun a => v.wF (f a)) (fun ψ : {ψ // int ψ} => v.wG ψ.1) A}
    {hB : LL (fun ψ : {ψ // int ψ} => v.wG ψ.1) (fun ψ : {ψ // int ψ} => v.wG ψ.1) B} :
    bH A hA * bG B hB = bH (mm A B) (hA.mm_ll h.wFf h.wGi h.wGi hB) := bl_mul _ _ _ rfl

/-- The projections. -/
def pF : LK (wO v f int) := bF J1 (J1_ll h.wFf)

/-- The projection to the internal functions. -/
def qG : LK (wO v f int) := bG J1 (J1_ll h.wGi)

theorem p_st : (LK.trR (wO v f int)).st h.pF = h.pF := by
  unfold pF; exact bl_st _ _ (funext fun a => funext fun b => J1_symm b a)

theorem p_F {A : Ff → Ff → T3} {hA : LL (fun a => v.wF (f a)) (fun a => v.wF (f a)) A} : h.pF * bF A hA = bF A hA := by
  unfold pF; exact bl_mul _ _ _ (J1_mm A)

theorem p_p : h.pF * h.pF = h.pF := by
  unfold pF; exact bl_mul _ _ _ (J1_mm J1)

theorem p_H {A : Ff → {ψ // int ψ} → T3} {hA : LL (fun a => v.wF (f a)) (fun ψ : {ψ // int ψ} => v.wG ψ.1) A} :
    h.pF * bH A hA = bH A hA := by
  unfold pF; exact bl_mul _ _ _ (J1_mm A)

theorem H_q {A : Ff → {ψ // int ψ} → T3} {hA : LL (fun a => v.wF (f a)) (fun ψ : {ψ // int ψ} => v.wG ψ.1) A} :
    bH A hA * h.qG = bH A hA := by
  unfold qG; exact bl_mul _ _ _ (mm_J1 A)

theorem q_G {A : {ψ // int ψ} → {ψ // int ψ} → T3}
    {hA : LL (fun ψ : {ψ // int ψ} => v.wG ψ.1) (fun ψ : {ψ // int ψ} => v.wG ψ.1) A} : h.qG * bG A hA = bG A hA := by
  unfold qG; exact bl_mul _ _ _ (J1_mm A)

/-- **The pair in the ring.** -/
theorem pairR (hP : LP v f int G M) :
    (LK.trR (wO v f int)).Pair h.pF h.qG (bF (rF f v.K) h.K_r) (bH (rH f int v.D) h.D_r) (bF G hP.G_ll) (bM M hP.M_ll) := by
  refine ⟨bl_st _ _ (funext fun a => funext fun b => hP.G_symm b a), ?_, ?_, h.p_F, ?_⟩
  · rw [h.bFF, h.HM]
    unfold pF; exact bl_add _ _ hP.GK
  · unfold qG; exact bl_mul _ _ _ hP.MD
  · unfold qG; exact bl_mul _ _ _ (J1_mm M)

theorem K_st : (LK.trR (wO v f int)).st (bF (rF f v.K) h.K_r) = bF (rF f v.K) h.K_r :=
  bl_st _ _ (funext fun _ => funext fun _ => h.ok.K_symm _ _)

/-- `E1` in the ring. -/
theorem E1_ring (hP : LP v f int G M) {x : F → T3} (hx : Vd v.wF x) :
    E1 v f int G M x = (LK.trR (wO v f int)).e1 (bF G hP.G_ll) (bM M hP.M_ll) (bF (rF f (Sx v x)) (h.lF (h.S_dd hx)))
      (bH (rH f int (Ex v x)) (h.lH (h.E_dd hx))) := by
  unfold E1 TrR.e1
  rw [h.bFF, h.MH, bl_tr, bl_tr]

theorem SxD_ring {x : F → T3} (hx : Vd v.wF x) (s : Shell v f x) :
    bF (int := int) (rF f (Sx v x)) (h.lF (h.S_dd hx)) * bH (rH f int v.D) h.D_r =
      -(bF (rF f v.K) h.K_r * bH (rH f int (Ex v x)) (h.lH (h.E_dd hx))) := by
  rw [h.FH, h.FH]
  exact (bl_neg _ _ fun a ψ => (congrFun (congrFun (h.SxD hx s) a) ψ).symm).symm

end

/-- **The first derivative does not depend on the pair.** -/
theorem E1_indep (hP : LP v f int G M) (hP' : LP v f int G' M') {x : F → T3} (hx : Vd v.wF x) (s : Shell v f x) :
    E1 v f int G M x = E1 v f int G' M' x := by
  haveI := h.wt
  rw [h.E1_ring hP hx, h.E1_ring hP' hx]
  exact TrR.pair_indep h.p_st h.K_st (h.pairR hP) (h.pairR hP') (bl_mem _ _ (h.dF (h.S_dd hx)))
    (bl_st _ _ (funext fun _ => funext fun _ => h.Sx_symm x _ _)) (bl_mem _ _ (h.dH (h.E_dd hx))) h.p_H (h.SxD_ring hx s)

end Loc

end YMFlow.M3.Proofs.Retained
