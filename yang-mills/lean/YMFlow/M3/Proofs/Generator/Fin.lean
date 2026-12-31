module

public import YMFlow.M3.Proofs.Generator.Izr

/-!
# l.generator, helper: the classes and the symmetries of `ℳ_c` and `ℳ₁`

`ℳ_c = ℛδ𝒩𝒢∘ + MΞ_c*` and `ℳ₁ = -aδ𝒢 + ½aδ𝒢a*𝒟* + Ĩ₀ℳ_c` are `O₁`, and `ℳ₁ - 𝓘₀ℳ_c` is `O₀`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.Generator

open YMFlow YMFlow.M3 YMFlow.Lib.Ward YMFlow.Lib.Taylor YMFlow.Lib.Resolvent

section Local

variable {N b : ℕ} [hb : Fact (1 ≤ b)] {X : Lie N} {κ κ₀ κ' : JSpace} {a : ℤ}

theorem Lc.mul_l {A : TKer N κ.Ty κ₀.Ty} (hA : LT b κ κ₀ A) (h : Lc X b κ κ₀ (oL b κ κ₀ A)) {F : ℝ → TKer N κ₀.Ty κ'.Ty}
    (hF : Rep X b κ₀ κ' a F) : Rep X b κ κ' a fun R => A.mul (F R) :=
  ((h κ' a).1 _ hF.rg).rep (fun _ hR => hA.mul_gt (hF.gt hR)) fun _ hR => (oLG_mul hA (hF.gt hR)).symm

theorem Lc.mul_r {A : TKer N κ.Ty κ₀.Ty} (hA : LT b κ κ₀ A) (h : Lc X b κ κ₀ (oL b κ κ₀ A)) {F : ℝ → TKer N κ'.Ty κ₀.Ty}
    (hF : Rep X b κ' κ₀ a F) : Rep X b κ' κ a fun R => (F R).mul A.adj :=
  ((h κ' a).2 _ hF.rg).rep (fun _ hR => (hF.gt hR).mul_lt hA.adj) fun _ hR => by rw [st_oL hA, oGL_mul (hF.gt hR) hA.adj]

end Local

variable {N : ℕ} {ε : ℝ} {K : Construction N ε} {q : ℕ} {Fd : M2.PertFlow K q} {J : JointData N} {X : Lie N}

section Facts

variable (hJo : Joint.Stmt N ε K) (hC : Compositions.Stmt N) (hSl : Slow.Stmt N ε K) (hS : Scaling.Stmt N ε K) (hq : 2 ≤ q)
  (hX : ‖X‖ = 1) (hV : J.Valid K (Fd.Winf 0) X)
include hJo hC hS hq hX hV

/-- `ℳ_c` is `O₁`. -/
theorem rep_Mc {M : ℝ → TKer N (Pt ℤ) (Link ℤ)} (hM : Rep X K.b .coarseP .coarseL 1 M) :
    Rep X K.b .coarseP .joint 1 fun R => McK K X J (dN K X J R) (M R) := by
  have hb : 1 ≤ K.b := (fact_b K).1
  have h1 := ((jk_Ph hJo hS hq hX hV).1.adj hb).mul_r hC hX hb
    ((jk_restr hb).mul_l hC hX hb (rep_dN hJo hC hS hq hX hV))
  have h2 := (jk_Xc hJo hq hX hV).1.mul_r hC hX hb hM
  exact h1.add h2

include hSl in
/-- The part of `ℳ₁` with the differences of the propagators is `O₀`. -/
theorem rep_aG : Rep X K.b .fineP .joint 0 fun R =>
    -((aK K X J).mul (dG K X J R)) + (HK K X J (dG K X J R)).mul (Db K X).adj := by
  have l := (mk_PF hJo hS hq hX hV).lf
  have la := lc_aK hJo hC hS hq hX hV
  have h1 := la.mul_l l.aK (rep_dG hJo hC hSl hS hq hX hV)
  have h2 := Rep.smul (1 / 2 : ℝ) (la.mul_r l.aK h1)
  exact h1.neg.add ((lc_Db hJo hC hS hq hX hV).mul_r l.Dj h2)

include hSl in
/-- `ℳ₁` is `O₁`. -/
theorem rep_M1 {M : ℝ → TKer N (Pt ℤ) (Link ℤ)} (hM : Rep X K.b .coarseP .coarseL 1 M) :
    Rep X K.b .fineP .joint 1 fun R => M1K K X J (dG K X J R) (dN K X J R) (M R) :=
  ((rep_aG hJo hC hSl hS hq hX hV).mono (by omega)).add
    ((jk_I0 hJo hq hX hV).1.mul_l hC hX (fact_b K).1 (rep_Mc hJo hC hS hq hX hV hM))

include hSl in
/-- **`ℳ₁ - 𝓘₀ℳ_c` is `O₀`**: `Ĩ₀ - 𝓘₀` annihilates the constants. -/
theorem rep_diff {M : ℝ → TKer N (Pt ℤ) (Link ℤ)} (hM : Rep X K.b .coarseP .coarseL 1 M) :
    Rep X K.b .fineP .joint 0 fun R => M1K K X J (dG K X J R) (dN K X J R) (M R) -
      (IzeroKer K X).mul (McK K X J (dN K X J R) (M R)) := by
  have hb : 1 ≤ K.b := (fact_b K).1
  have j0 := (jk_I0 hJo hq hX hV).1
  have jz : Jk X K.b .fineP .coarseP (IzeroKer K X) := jk_Iz hb
  obtain ⟨-, -, -, -, -, -, -, -, -, hA⟩ := hSl q hq Fd X hX J hV.2
  have h0 : ∀ c, (Itilde0 K X J.So J.Go J.I - IzeroKer K X).MapsAtZero (Compositions.jAffine K.b .coarseP c 0) 0 := fun c => by
    have e1 : Compositions.jAffine K.b .coarseP c 0 = fun _ : Pt ℤ => c none := by
      funext s
      show (1 : ℝ) • (c none + ∑ k, _ • (0 : Lie N)) = _
      simp
    have e2 : ∀ {S : Type} (p : S → Dir → ℝ), affineFun p (c none) 0 = fun _ => c none := fun p => by
      funext s; show c none + ∑ k, _ • (0 : Lie N) = _; simp
    have h1 := hA (c none) 0
    rw [e2, e2] at h1
    rw [e1, ← sub_self fun _ : Pt ℤ => c none]
    exact maps_sub h1 (Iz_const hb _)
  have rM := rep_Mc hJo hC hS hq hX hV hM
  have h2 : Rep X K.b .fineP .joint 0 _ := gain_one hC hb hX (jk_sub j0 jz) h0 rM
  refine ((rep_aG hJo hC hSl hS hq hX hV).add h2).congr fun R hR => ?_
  have e : (Itilde0 K X J.So J.Go J.I - IzeroKer K X).mul (McK K X J (dN K X J R) (M R)) =
      (Itilde0 K X J.So J.Go J.I).mul (McK K X J (dN K X J R) (M R)) - (IzeroKer K X).mul (McK K X J (dN K X J R) (M R)) := by
    have g := rM.gt hR
    refine oG_inj (b := K.b) (κ := .fineP) (κ' := .joint) ((j0.lt.sub jz.lt).mul_gt g) ((j0.lt.mul_gt g).sub (jz.lt.mul_gt g)) ?_
    rw [← oLG_mul (j0.lt.sub jz.lt) g, oG_sub (j0.lt.mul_gt g) (jz.lt.mul_gt g), ← oLG_mul j0.lt g, ← oLG_mul jz.lt g,
      sub_eq_add_neg (Itilde0 K X J.So J.Go J.I), oL_add j0.lt jz.lt.neg, oL_neg jz.lt, ← sub_eq_add_neg, sub_mul]
  rw [e]
  unfold M1K
  abel

omit hC in
/-- `ℳ₁` commutes with the inversion. -/
theorem inv_M1 {R : ℝ} (hR : 2 ≤ R) {M : TKer N (Pt ℤ) (Link ℤ)} (hM : M.CommInversion ptSites linkSites) :
    (M1K K X J (dG K X J R) (dN K X J R) M).CommInversion (finePtSites K.b) (jointLinkSites K.b) := by
  obtain ⟨⟨g1, n1⟩, ⟨-, -, g2⟩, -, -, n2⟩ := pair_sym hJo hq hX hV hR
  have iG : (dG K X J R).CommInversion (jointLinkSites K.b) (jointLinkSites K.b) := YMFlow.Lib.Resolvent.ci_sub g2 g1
  have iN : (dN K X J R).CommInversion (finePtSites K.b) (jointLinkSites K.b) := YMFlow.Lib.Resolvent.ci_sub n2 n1
  have iD := (sym_Dp hJo hq hX hV).2.2
  have iI : J.I.CommInversion (fineLinkSites K.b) linkSites := hV.2.2.2.2.2.2.1
  have kj := iok_sites K.b .joint
  have kf := iok_sites K.b .fineP
  have ia : (aK K X J).CommInversion (finePtSites K.b) (jointLinkSites K.b) :=
    inv_jrow iD (inv_neg (inv_mul (iok_sites K.b .fineL) iD iI))
  have iaG := inv_mul kj ia iG
  have iH : (HK K X J (dG K X J R)).CommInversion (finePtSites K.b) (finePtSites K.b) :=
    inv_smul _ (inv_mul kj iaG (YMFlow.Lib.Resolvent.ci_adj ia))
  have iM : (McK K X J (dN K X J R) M).CommInversion ptSites (jointLinkSites K.b) :=
    YMFlow.Lib.Resolvent.ci_add (inv_mul kj (inv_mul kf inv_restr iN) (jk_Ph hJo hS hq hX hV).2)
      (inv_mul iok_link hM (YMFlow.Lib.Resolvent.ci_adj (jk_Xc hJo hq hX hV).2))
  exact YMFlow.Lib.Resolvent.ci_add (YMFlow.Lib.Resolvent.ci_add (inv_neg iaG) (inv_mul kf iH (YMFlow.Lib.Resolvent.ci_adj inv_Db))) (inv_mul iok_pt (jk_I0 hJo hq hX hV).2 iM)

end Facts

end YMFlow.M3.Proofs.Generator
