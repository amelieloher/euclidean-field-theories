module

public import YMFlow.M3.Proofs.Generator.Aff
public import YMFlow.M3.Proofs.Generator.Cls
public import YMFlow.M3.Proofs.Generator.Inv
public import YMFlow.M3.Proofs.Generator.Grw

/-!
# l.generator, helper: the equations on the coarse lattice, order by order in `t`

For `c = O_0`, `h = O_{-1}` with `c𝒦 = 𝒟h`, `h𝒟 = 0`, `c = c*` there is `M = O_1` with `𝒟M + M*𝒟* = c`, `M𝒦 = h`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.Generator

open YMFlow YMFlow.M3 YMFlow.Lib.Ward YMFlow.Lib.Taylor

variable {N b : ℕ} {X : Lie N}

/-- The facts of `𝒦` on the coarse lattice. -/
structure CK (X : Lie N) (b : ℕ) (Kc : TKer N (Link ℤ) (Link ℤ)) : Prop where
  jk : Jk X b .coarseL .coarseL Kc
  sy : Kc.adj = Kc
  kd : Kc.mul (Dker0 X) = 0
  kz : KK (Kc 0)
  sc : ∀ e e', ∃ r : ℝ, Kc 0 e e' = r • (1 : LieEnd N)
  inv : Kc.CommInversion linkSites linkSites
  aff : ∀ c d, Kc.MapsAtZero (Compositions.jAffine b .coarseL c d) 0

/-- A pair on the coarse lattice with the classes of B:404. -/
structure CP (X : Lie N) (b : ℕ) (Kc : TKer N (Link ℤ) (Link ℤ)) (G : ℝ → TKer N (Link ℤ) (Link ℤ))
    (Nk : ℝ → TKer N (Pt ℤ) (Link ℤ)) : Prop where
  rG : Rep X b .coarseL .coarseL 2 G
  rN : Rep X b .coarseP .coarseL 1 Nk
  sym : ∀ R : ℝ, 2 ≤ R → (G R).adj = G R
  gk : ∀ R : ℝ, 2 ≤ R → (G R).mul Kc + (Dker0 X).mul (Nk R) = TKer.one
  nd : ∀ R : ℝ, 2 ≤ R → (Nk R).mul (Dker0 X) = TKer.one

/-- The residual data of which the orders `< n` vanish. -/
structure St (X : Lie N) (b : ℕ) (Kc : TKer N (Link ℤ) (Link ℤ)) (n : ℕ) (c : ℝ → TKer N (Link ℤ) (Link ℤ))
    (h : ℝ → TKer N (Pt ℤ) (Link ℤ)) : Prop where
  rc : Rep X b .coarseL .coarseL 0 c
  rh : Rep X b .coarseP .coarseL (-1) h
  vc : ∀ R : ℝ, 2 ≤ R → Van n (c R)
  vh : ∀ R : ℝ, 2 ≤ R → Van n (h R)
  sym : ∀ R : ℝ, 2 ≤ R → (c R).adj = c R
  ck : ∀ R : ℝ, 2 ≤ R → (c R).mul Kc = (Dker0 X).mul (h R)
  hd : ∀ R : ℝ, 2 ≤ R → (h R).mul (Dker0 X) = 0
  ic : ∀ R : ℝ, 2 ≤ R → (c R).CommInversion linkSites linkSites
  ih : ∀ R : ℝ, 2 ≤ R → (h R).CommInversion ptSites linkSites

theorem D_jk (X : Lie N) (b : ℕ) : Jk X b .coarseL .coarseP (Dker0 X) := ⟨D_exp X, YMFlow.Lib.Resolvent.D_mag X, YMFlow.Lib.Resolvent.D_col X⟩

theorem Jk.lt {κ κ₀ : JSpace} {J : TKer N κ.Ty κ₀.Ty} (h : Jk X b κ κ₀ J) : LT b κ κ₀ J := lt_exp h.exp

/-- The growth of a family of a class. -/
theorem Rep.gt {κ κ' : JSpace} {a : ℤ} {F : ℝ → TKer N κ.Ty κ'.Ty} (h : Rep X b κ κ' a F) {R : ℝ} (hR : 2 ≤ R) :
    GT b κ κ' (F R) := by
  obtain ⟨c, φ, h1, h2⟩ := h.rep
  have h3 : F R = oF X (κ.sites b) (κ'.sites b) fun j s s' => fc X (κ.sites b) (κ'.sites b) (F R) j s s' :=
    (YMFlow.Lib.Resolvent.ofFrame_frPoly X _ _ (F R)).symm
  rw [h3]
  refine gt_oF X ?_
  choose B₀ m hB₀ hb₀ using fun j => (h1 j).poly_u fun p : Rg × TyJ × TyJ × LieIdx N × LieIdx N => lr_half p.1
  have hl := lr_half ⟨R, hR⟩
  set B : Fin 3 → ℝ := fun j => B₀ j * (lr ⟨R, hR⟩ + 2) ^ c
  have hB : ∀ j, 0 ≤ B j := fun j => mul_nonneg (hB₀ j) (pow_nonneg (by linarith) _)
  have hb : ∀ j τ τ' α β x, |φ j ⟨R, hR⟩ τ τ' α β x| ≤ B j * (1 + enorm4 x) ^ m j := fun j τ τ' α β x =>
    hb₀ j (⟨R, hR⟩, τ, τ', α, β) x
  have hB0 : 0 ≤ ∑ j, B j := Finset.sum_nonneg fun j _ => hB j
  refine ⟨∑ j, m j, 3 * ∑ j, B j, by positivity, fun p q => ?_⟩
  have e0 : ∀ j : Fin 3, |tl (TKer.lab fun j s s' => fc X (κ.sites b) (κ'.sites b) (F R) j s s') p q j| ≤
      (∑ j, B j) * (wS (κ.sites b) p ^ (∑ j, m j) * wS (κ'.sites b) q ^ ∑ j, m j) := fun j => by
    refine (le_of_eq (congrArg abs (h2 j ⟨R, hR⟩ p.1 q.1 p.2 q.2))).trans ((hb j _ _ _ _ _).trans ?_)
    have h5 := wS_one_le (κ.sites b) p
    have h6 := wS_one_le (κ'.sites b) q
    have h7 : 1 + enorm4 ((κ.sites b).pos p.1 - (κ'.sites b).pos q.1) ≤ wS (κ.sites b) p * wS (κ'.sites b) q := by
      have h8 := enorm4_add_le ((κ.sites b).pos p.1) (-(κ'.sites b).pos q.1)
      rw [enorm4_neg, ← sub_eq_add_neg] at h8
      have h9 := YMFlow.Lib.Misc.enorm4_nonneg ((κ.sites b).pos p.1)
      have h10 := YMFlow.Lib.Misc.enorm4_nonneg ((κ'.sites b).pos q.1)
      unfold wS; nlinarith
    have h11 := YMFlow.Lib.Misc.enorm4_nonneg ((κ.sites b).pos p.1 - (κ'.sites b).pos q.1)
    rw [← mul_pow]
    refine mul_le_mul (Finset.single_le_sum (f := B) (fun i _ => hB i) (Finset.mem_univ j)) ?_ (by positivity) hB0
    exact (pow_le_pow_left₀ (by positivity) h7 _).trans (pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le h5 h6)
      (Finset.single_le_sum (f := m) (fun i _ => Nat.zero_le _) (Finset.mem_univ j)))
  unfold n3
  linarith [e0 0, e0 1, e0 2]

end YMFlow.M3.Proofs.Generator
