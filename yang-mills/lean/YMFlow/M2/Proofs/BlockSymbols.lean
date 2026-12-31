module

public import YMFlow.M2.Proofs.BlockSymbols.Fam
public import YMFlow.M2.Proofs.BlockSymbols.Tb
import YMFlow.Lib.Misc.Misc14

/-!
# x.blocksymbols (11:370-408, Steps 3-4 of the proof of l.determinant)

`|[t²]Tr(𝒪𝒳)| ≤ C/η` and `|[t²]Tr(𝒪'𝒵)| ≤ C/η`, uniformly in `ϑ ∈ [0,1]`, `‖X‖ = 1`, `0 < η ≤ 1`.

With `𝒜_ϑ = N^{-1/2}` the two traces are `-½Tr(𝒢(Q-1))`, where `Q = (𝒜𝒜*)⁻¹` (resp. `(ℬℬ*)⁻¹`) and `𝒢` is the inverse of
`SI + η²N` (resp. `SII + η²N_ℬ`) (`PA.red`, `box_I`, `box_II`). The family of these operators satisfies the lower bounds of
Step 3 with a low mode space independent of all parameters (`boxI`, `boxII`), on which the generator `Q-1` vanishes at `k = 0`
(`VA_gen`, `VB_gen`); Step 4 is `trace_bound`.
-/

public section

noncomputable section

namespace YMFlow.M2.Proofs.BlockSymbols

open YMFlow YMFlow.M2 YMFlow.Lib.Torus Matrix
open scoped Matrix

/-! ## The two operators in the coordinates of 11:371 -/

section Oper

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] {a : Matrix ι ι ℝ} {a' : Matrix κ κ ℝ}
  {Q A A' Ai : TKernel ι ι} {QB B B' Bi : TKernel κ κ} {D : TKernel ι κ} {θ : ℝ}

/-- `∇_ϑ∇_ϑ* = 𝒜_ϑ⁻¹(D N_ℬ⁻¹ D*)𝒜_ϑ⁻¹`. -/
private theorem grad_I (ha : a.transpose = -a) (ha' : a'.transpose = -a') (p : PA a Q θ A A' Ai)
    (pB : PA a' QB θ B B' Bi) (cD : IsCov a a' D) : (Ai.mul (D.mul B)).mul (Ai.mul (D.mul B)).adj =
      (Ai.mul (D.mul ((Nk θ QB).inv.mul D.adj))).mul Ai := by
  have k := fun {ν ν' : Type} [Fintype ν] [Fintype ν'] {b : Matrix ν ν ℝ} {b' : Matrix ν' ν' ℝ} {x : TKernel ν ν'}
    (hx : IsCov b b' x) => YMFlow.Lib.Misc.isCov_kbt hx
  have cDa := YMFlow.Lib.Misc.isCov_adj ha ha' cD
  have cDB := YMFlow.Lib.Misc.isCov_mul cD pB.cA
  have cBD := YMFlow.Lib.Misc.isCov_mul pB.cA cDa
  rw [YMFlow.Lib.SUChart.adj_mul, YMFlow.Lib.SUChart.adj_mul, p.sAi, pB.sA, ← pB.hNi,
    ← YMFlow.Lib.Misc.rmul_assoc (k (YMFlow.Lib.Misc.isCov_mul p.cAi cDB)) (k cBD) (k p.cAi),
    YMFlow.Lib.Misc.rmul_assoc (k p.cAi) (k cDB) (k cBD), YMFlow.Lib.Misc.rmul_assoc (k cD) (k pB.cA) (k cBD),
    ← YMFlow.Lib.Misc.rmul_assoc (k pB.cA) (k pB.cA) (k cDa)]

/-- `∇_ϑ*∇_ϑ = ℬ_ϑ(D*ND)ℬ_ϑ`. -/
private theorem grad_II (ha : a.transpose = -a) (ha' : a'.transpose = -a') (p : PA a Q θ A A' Ai)
    (pB : PA a' QB θ B B' Bi) (cD : IsCov a a' D) : (Ai.mul (D.mul B)).adj.mul (Ai.mul (D.mul B)) =
      (B.mul (D.adj.mul ((Nk θ Q).mul D))).mul B := by
  have k := fun {ν ν' : Type} [Fintype ν] [Fintype ν'] {b : Matrix ν ν ℝ} {b' : Matrix ν' ν' ℝ} {x : TKernel ν ν'}
    (hx : IsCov b b' x) => YMFlow.Lib.Misc.isCov_kbt hx
  have cDa := YMFlow.Lib.Misc.isCov_adj ha ha' cD
  have cDB := YMFlow.Lib.Misc.isCov_mul cD pB.cA
  have cBD := YMFlow.Lib.Misc.isCov_mul pB.cA cDa
  have cN := YMFlow.Lib.Misc.isCov_mul p.cAi p.cAi
  have cND := YMFlow.Lib.Misc.isCov_mul cN cD
  have cS := YMFlow.Lib.Misc.isCov_mul cDa cND
  rw [YMFlow.Lib.SUChart.adj_mul, YMFlow.Lib.SUChart.adj_mul, p.sAi, pB.sA, ← p.hN,
    YMFlow.Lib.Misc.rmul_assoc (k cBD) (k p.cAi) (k (YMFlow.Lib.Misc.isCov_mul p.cAi cDB)),
    ← YMFlow.Lib.Misc.rmul_assoc (k p.cAi) (k p.cAi) (k cDB),
    YMFlow.Lib.Misc.rmul_assoc (k pB.cA) (k cDa) (k (YMFlow.Lib.Misc.isCov_mul cN cDB)),
    YMFlow.Lib.Misc.rmul_assoc (k pB.cA) (k cS) (k pB.cA), YMFlow.Lib.Misc.rmul_assoc (k cDa) (k cND) (k pB.cA),
    YMFlow.Lib.Misc.rmul_assoc (k cN) (k cD) (k pB.cA)]

end Oper

variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ} {K : Construction N ε} {W0 : LocalAction N c Cj} {X : Lie N} {η θ c₀ α : ℝ}

/-- The two paths at one `ϑ`. -/
private theorem paths (hC : Covariant.Stmt) (p : Pr K W0 c₀) (hc : 0 < c₀) (hX : ‖X‖ = 1) (hP : PathDomain K W0 X η)
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    PA (adPair X K.b) (AAstar K W0 X).inv θ (Atheta K W0 X θ) (tkDeriv (Atheta K W0 X) θ) (Atheta K W0 X θ).inv ∧
    PA (adFun X K.b) (BBstar K.b X).inv θ (Btheta K.b X θ) (tkDeriv (Btheta K.b X) θ) (Btheta K.b X θ).inv := by
  obtain ⟨fA, fB, -, h⟩ := hP
  have hx : ∀ _ : Unit, ‖X‖ = 1 := fun _ => hX
  exact ⟨pa_of hC (anti_pair X K.b) ((bc_Q p hx hc).1.cov ()) fA (fun _ => rfl)
      (fun s hs => ⟨(h s hs).1, (h s hs).2.2.1⟩) hθ,
    pa_of hC (YMFlow.Lib.Taylor.adFun_transpose X K.b) ((bc_QB p hx).1.cov ()) fB (fun _ => rfl)
      (fun s hs => ⟨(h s hs).2.1, (h s hs).2.2.2.1⟩) hθ⟩

/-- `𝒢 = 𝒜_ϑ𝒪𝒜_ϑ`. -/
private def GI (K : Construction N ε) (W0 : LocalAction N c Cj) (X : Lie N) (θ η : ℝ) :
    TKernel (CellIdx K.b N ⊕ CellIdx 1 N) (CellIdx K.b N ⊕ CellIdx 1 N) :=
  ((Atheta K W0 X θ).mul (Oresolv K W0 X θ η)).mul (Atheta K W0 X θ)

/-- `𝒢' = ℬ_ϑ𝒪'ℬ_ϑ`. -/
private def GII (K : Construction N ε) (W0 : LocalAction N c Cj) (X : Lie N) (θ η : ℝ) :
    TKernel (FunIdx K.b N) (FunIdx K.b N) :=
  ((Btheta K.b X θ).mul (Oresolv' K W0 X θ η)).mul (Btheta K.b X θ)

private theorem box_I (hC : Covariant.Stmt) (p : Pr K W0 c₀) (hc : 0 < c₀)
    {X₀ : Lie N} {Ai Bi} (r : Ref K W0 X₀ α Ai Bi) (hX : ‖X‖ = 1) (hP : PathDomain K W0 X η)
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1) : IsCov (adPair X K.b) (adPair X K.b) (GI K W0 X θ η) ∧
      (SI K W0 X θ + (η ^ 2) • Nk θ (AAstar K W0 X).inv).mul (GI K W0 X θ η) = TKernel.one ∧
      2 * ((Oresolv K W0 X θ η).mul (Xgen K W0 X θ)).Tr 2 =
        -((GI K W0 X θ η).mul ((AAstar K W0 X).inv - TKernel.one)).Tr 2 := by
  obtain ⟨pA, pB⟩ := paths hC p hc hX hP hθ
  have hx : ∀ _ : Unit, ‖X‖ = 1 := fun _ => hX
  have ha := anti_pair X K.b
  have hR := pA.red ha ((bc_Q p hx hc).1.cov ()) (hP.2.2.2 θ hθ).2.2.2.2.1
  refine ⟨hR.1, ?_, hR.2.2⟩
  have cD := (bc_DD p hx).cov ()
  have e : Ktheta K W0 X θ + (Dtheta K W0 X θ).mul (Dtheta K W0 X θ).adj + (η ^ 2) • TKernel.one =
      (Atheta K W0 X θ).mul ((tkSum (Ktilde K.b W0 X) TKernel.one).mul (Atheta K W0 X θ)) +
        ((Atheta K W0 X θ).inv.mul (EI K X θ)).mul (Atheta K W0 X θ).inv + (η ^ 2) • TKernel.one := by
    rw [Ktheta, pA.sA, EI, ← grad_I ha (YMFlow.Lib.Taylor.adFun_transpose X K.b) pA pB cD]; rfl
  have h2 := hR.2.1
  rw [e, pA.form1 ((bc_G p hx).cov ()) ((bc_EI p r hx (θ := fun _ => θ) (fun _ => hθ) hC).cov ()), ← e] at h2
  exact h2

private theorem box_II (hC : Covariant.Stmt) (p : Pr K W0 c₀) (hc : 0 < c₀) (hX : ‖X‖ = 1) (hP : PathDomain K W0 X η)
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1) : IsCov (adFun X K.b) (adFun X K.b) (GII K W0 X θ η) ∧
      (SII K W0 X θ + (η ^ 2) • Nk θ (BBstar K.b X).inv).mul (GII K W0 X θ η) = TKernel.one ∧
      2 * ((Oresolv' K W0 X θ η).mul (Zgen K.b X θ)).Tr 2 =
        -((GII K W0 X θ η).mul ((BBstar K.b X).inv - TKernel.one)).Tr 2 := by
  obtain ⟨pA, pB⟩ := paths hC p hc hX hP hθ
  have hx : ∀ _ : Unit, ‖X‖ = 1 := fun _ => hX
  have ha := YMFlow.Lib.Taylor.adFun_transpose X K.b
  have hR := pB.red ha ((bc_QB p hx).1.cov ()) (hP.2.2.2 θ hθ).2.2.2.2.2
  refine ⟨hR.1, ?_, hR.2.2⟩
  have e : (Dtheta K W0 X θ).adj.mul (Dtheta K W0 X θ) + (η ^ 2) • TKernel.one =
      ((Btheta K.b X θ).mul (SII K W0 X θ)).mul (Btheta K.b X θ) + (η ^ 2) • TKernel.one := by
    rw [SII, ← grad_II (anti_pair X K.b) ha pA pB ((bc_DD p hx).cov ())]; rfl
  have h2 := hR.2.1
  rw [e, pB.form2 ((bc_SII p hx (θ := fun _ => θ) (fun _ => hθ) hc).cov ()), ← e] at h2
  exact h2

/-! ## The families over all parameters -/

/-- `(X, ϑ, η)` with `‖X‖ = 1`, `ϑ ∈ [0,1]`, `0 < η ≤ 1`. -/
private def Par (N : ℕ) : Type :=
  {t : Lie N × ℝ × ℝ // ‖t.1‖ = 1 ∧ t.2.1 ∈ Set.Icc (0 : ℝ) 1 ∧ 0 < t.2.2 ∧ t.2.2 ≤ 1}

/-- `[t²]Tr(𝒢(Q-1)) = O(η⁻¹)` for a family with the symbols of `Box`. -/
private theorem fam_bound (hC : Covariant.Stmt) {ι Λ : Type} [Fintype ι] [DecidableEq ι] {e θ : Λ → ℝ} (he : EOk e)
    (hθ : ∀ l, θ l ∈ Set.Icc (0 : ℝ) 1) {A : Λ → Matrix ι ι ℝ} (hA : AdOk A) {S Q G : Λ → TKernel ι ι}
    (hS : BC A A S) (hQ : BC A A Q) (hG : ∀ l, IsCov (A l) (A l) (G l))
    (hTG : ∀ l, (S l + (e l ^ 2) • Nk (θ l) (Q l)).mul (G l) = TKernel.one) {κ ν : Type} [Fintype κ] [Fintype ν]
    [DecidableEq ν] {V : Matrix ι ν ℂ} (hV : Vᴴ * V = 1)
    (hAc : ∀ l, (A l).map ((↑) : ℝ → ℂ) * (V * Vᴴ) = V * Vᴴ * (A l).map ((↑) : ℝ → ℂ))
    {F : (Dir → ℝ) → Matrix κ ι ℂ} (hF : ∀ l k, rs (Q l) k = (F k)ᴴ * F k) {n : ℝ}
    (hn : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ k, NBd (Nh t (F k)) n) (hg : V * Vᴴ * ((F 0)ᴴ * F 0 - 1) * (V * Vᴴ) = 0)
    {b : ℝ} (hb : 0 < b) (hB : ∀ l, Box (rs (S l)) (V * Vᴴ) b) :
    ∃ C : ℝ, ∀ l, |((G l).mul (Q l - TKernel.one)).Tr 2| ≤ C / e l := by
  have eN : ∀ l k, rs (Nk (θ l) (Q l)) k = Nh (θ l) (F k) := fun l k => rs_Nk hC (hQ.cov l) (hF l k) _
  have h0 : 0 < n := (hn 0 ⟨le_rfl, zero_le_one⟩ 0).pos
  refine trace_bound hC he hA ?_ ?_ hAc hS (bc_Nk hQ hθ) (hQ.sub BC.one) hG hTG hb hb (inv_pos.2 h0)
    (fun l => (hB l).herm) (fun l => (hB l).nonneg) (fun l => (hB l).low) (fun l => (hB l).low0)
    (fun l => (hB l).zero) (fun l k => ?_) (fun l k _ v => ?_) fun l => ?_
  · have : V * Vᴴ * (V * Vᴴ) = V * (Vᴴ * V) * Vᴴ := by simp only [Matrix.mul_assoc]
    rw [this, hV, Matrix.mul_one]
  · rw [conjTranspose_mul, conjTranspose_conjTranspose]
  · rw [eN]; exact (hn _ (hθ l) k).herm
  · rw [eN]; exact (hn _ (hθ l) k).low v
  · have e1 : Q l - TKernel.one = Q l + (-1 : ℝ) • TKernel.one := by rw [neg_smul, one_smul, sub_eq_add_neg]
    have e2 : rs (Q l - TKernel.one) 0 = (F 0)ᴴ * F 0 - 1 := by
      rw [e1, rs_add' hC (hQ.cov l) (YMFlow.Lib.Misc.isCov_smul _ YMFlow.Lib.Misc.isCov_one), rs_smul, rs_one, hF]
      simp [sub_eq_add_neg]
    rw [e2]; exact hg

private theorem bound_I (hC : Covariant.Stmt) (p : Pr K W0 c₀) (hc : 0 < c₀)
    (hP : ∀ X : Lie N, ‖X‖ = 1 → ∀ η : ℝ, 0 < η → PathDomain K W0 X η) {X₀ : Lie N} {Ai Bi}
    (r : Ref K W0 X₀ α Ai Bi) : ∃ C : ℝ, ∀ l : Par N, |((GI K W0 l.1.1 l.1.2.1 l.1.2.2).mul
      ((AAstar K W0 l.1.1).inv - TKernel.one)).Tr 2| ≤ C / l.1.2.2 := by
  have hb := Lib.Misc.K_b_pos K
  have hx : ∀ l : Par N, ‖l.1.1‖ = 1 := fun l => l.2.1
  have hθ : ∀ l : Par N, l.1.2.1 ∈ Set.Icc (0 : ℝ) 1 := fun l => l.2.2.1
  have h := fun l : Par N => box_I hC p hc r (hx l) (hP _ (hx l) _ l.2.2.2.1) (hθ l)
  obtain ⟨a, ha, hB⟩ := boxI (p.d1 X₀ r.hX) (p.KtSelf X₀ r.hX) hb r.s
  have hV : ∀ X, VA K W0 X = VA K W0 X₀ := fun X => by rw [VA, VA, rs_congr0 (changeA0 K W0 X X₀)]
  have hx0 : ∀ _ : Unit, ‖X₀‖ = 1 := fun _ => r.hX
  refine fam_bound hC (e := fun l : Par N => l.1.2.2) (fun l => l.2.2.2) hθ (ok_pair hx K.b) (bc_SI p r hx hθ hC hc)
    (bc_Q p hx hc).1 (fun l => (h l).1) (fun l => (h l).2.1) (VA_iso (p.d1 X₀ r.hX).d0 hb) (fun l => ?_)
    (fun l k => rs_QA r _ k) (fun t ht k => nbdA r.s ht k) (VA_gen (p.d1 X₀ r.hX).d0 hb r.s) ha fun l => ?_
  · have := VA_comm (p.d1 _ (hx l)).d0 hb
    rwa [hV] at this
  · have hR := bc_RB p r hx0 (θ := fun _ => l.1.2.1) (fun _ => hθ l) hC
    have h1 := hB _ (hθ l) (fun k => rs (Nk l.1.2.1 (BBstar K.b X₀).inv).inv k) fun k => by
      have e := congrArg (fun O => rs O k) (hR.2 ())
      have ha' := YMFlow.Lib.Taylor.adFun_transpose X₀ K.b
      have cN := (bc_NB p hx0 (θ := fun _ => l.1.2.1) (fun _ => hθ l)).cov ()
      beta_reduce at e
      rwa [rs_mul' hC ha' ha' ha' cN (hR.1.cov ()), rs_one,
        rs_Nk hC ((bc_QB p hx0).1.cov ()) (rs_QB r X₀ k)] at e
    rw [rs_congr0 (SI0 K W0 l.1.1 X₀ l.1.2.1)]
    rwa [show rs (SI K W0 X₀ l.1.2.1) = _ from funext fun k => rs_SI p r hx0 hC hc () (hθ l) k]

private theorem bound_II (hC : Covariant.Stmt) (p : Pr K W0 c₀) (hc : 0 < c₀)
    (hP : ∀ X : Lie N, ‖X‖ = 1 → ∀ η : ℝ, 0 < η → PathDomain K W0 X η) {X₀ : Lie N} {Ai Bi}
    (r : Ref K W0 X₀ α Ai Bi) : ∃ C : ℝ, ∀ l : Par N, |((GII K W0 l.1.1 l.1.2.1 l.1.2.2).mul
      ((BBstar K.b l.1.1).inv - TKernel.one)).Tr 2| ≤ C / l.1.2.2 := by
  have hb := Lib.Misc.K_b_pos K
  have hx : ∀ l : Par N, ‖l.1.1‖ = 1 := fun l => l.2.1
  have hθ : ∀ l : Par N, l.1.2.1 ∈ Set.Icc (0 : ℝ) 1 := fun l => l.2.2.1
  have h := fun l : Par N => box_II hC p hc (hx l) (hP _ (hx l) _ l.2.2.2.1) (hθ l)
  obtain ⟨a, ha, hB⟩ := boxII (p.d1 X₀ r.hX).d0 hb r.s
  have hV : ∀ X, VB K X = VB K X₀ := fun X => by rw [VB, VB, rs_congr0 (changeB0 X X₀ K.b)]
  have hx0 : ∀ _ : Unit, ‖X₀‖ = 1 := fun _ => r.hX
  refine fam_bound hC (e := fun l : Par N => l.1.2.2) (fun l => l.2.2.2) hθ (ok_fun hx K.b) (bc_SII p hx hθ hc)
    (bc_QB p hx).1 (fun l => (h l).1) (fun l => (h l).2.1) (VB_iso (p.d1 X₀ r.hX).d0 hb) (fun l => ?_)
    (fun l k => rs_QB r _ k) (fun t ht k => nbdB r.s ht k) (VB_gen (p.d1 X₀ r.hX).d0 hb r.s) ha fun l => ?_
  · have := VB_comm (p.d1 _ (hx l)).d0
    rwa [hV] at this
  · rw [rs_congr0 (SII0 K W0 l.1.1 X₀ l.1.2.1)]
    rw [show rs (SII K W0 X₀ l.1.2.1) = _ from funext fun k => rs_SII p r hx0 hC hc () (hθ l) k]
    exact hB _ (hθ l)

/-- Half of a bounded trace. -/
private theorem half_bound {T T' C η : ℝ} (hη : 0 < η) (h : 2 * T = -T') (hC : |T'| ≤ C / η) : |T| ≤ |C| / η := by
  have h1 : T = -T' / 2 := by linarith
  have h2 : C / η ≤ |C| / η := div_le_div_of_nonneg_right (le_abs_self C) hη.le
  rw [h1, abs_div, abs_neg, abs_two]
  linarith [abs_nonneg T']

theorem proof : ∀ (N : ℕ) (ε : ℝ) (K : _root_.YMFlow.Construction N ε), (_root_.YMFlow.M2.KmAll.Stmt N ε K) →
    (_root_.YMFlow.M2.DetInterp.Stmt N ε K) → (_root_.YMFlow.M2.ChangeVariables.Stmt N ε K) →
    (_root_.YMFlow.M2.Covariant.Stmt) → (_root_.YMFlow.M2.CovOps.Stmt N ε K) →
    (_root_.YMFlow.Symbols.Stmt N ε K) → _root_.YMFlow.M2.BlockSymbols.Stmt N ε K := by
  intro N ε K _ hD hCV hC hCO _ q hq Fd
  obtain ⟨c₀, p⟩ := pr K hC hCV hCO q hq Fd
  by_cases hE : ∃ X : Lie N, ‖X‖ = 1
  swap
  · exact ⟨0, fun X hX => (hE ⟨X, hX⟩).elim⟩
  obtain ⟨X₀, hX₀⟩ := hE
  have hc := (p.d1 X₀ hX₀).c0
  have hP : ∀ X : Lie N, ‖X‖ = 1 → ∀ η : ℝ, 0 < η → PathDomain K (Fd.Winf 0) X η := fun X hX η hη =>
    (hD q hq Fd X hX η hη).1
  obtain ⟨α, Ai, Bi, s, h1, h2⟩ := exists_Sy (p.d1 X₀ hX₀) (p.invB X₀ hX₀)
  have r : Ref K (Fd.Winf 0) X₀ α Ai Bi := ⟨hX₀, s, h1, h2⟩
  obtain ⟨C₁, b1⟩ := bound_I hC p hc hP r
  obtain ⟨C₂, b2⟩ := bound_II hC p hc hP r
  refine ⟨max |C₁| |C₂|, fun X hX η hη hη1 θ hθ => ?_⟩
  have t1 := (box_I hC p hc r hX (hP X hX η hη) hθ).2.2
  have t2 := (box_II hC p hc hX (hP X hX η hη) hθ).2.2
  let l : Par N := ⟨(X, θ, η), hX, hθ, hη, hη1⟩
  exact ⟨(half_bound hη t1 (b1 l)).trans (div_le_div_of_nonneg_right (le_max_left _ _) hη.le),
    (half_bound hη t2 (b2 l)).trans (div_le_div_of_nonneg_right (le_max_right _ _) hη.le)⟩

end YMFlow.M2.Proofs.BlockSymbols
