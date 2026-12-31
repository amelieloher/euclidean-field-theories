module

public import YMFlow.M2.Proofs.FixedField.S1.Gc
public import YMFlow.M2.Proofs.FixedField.S1.Coord
public import YMFlow.M2.Proofs.FixedField.S4.Env
public import YMFlow.M2.Proofs.FixedField.S1.Flat2

/-!
# l.fixedfield, helper: the torus envelope, setting and criticality

On one torus, for a small coarse field `B` and coarse directions `(g,u)`, `(g',u')`:
`βc(b) = bch(b₁u_g + b₂u'_{g'}, B)` (so `exp βc(b) = exp(b₁u_g + b₂u'_{g'}) exp B`),
`Qe(z, b) = Φ(exp(z)U₀, exp βc(b))` in the free coordinates `z` at `U₀ = U_*(e^B)`, and
`ae(b)` the coordinates of `U_*(exp βc(b)) U₀⁻¹`. Then `𝒢(βc(b)) = Qe(ae(b), b)` (`Gc_eq`), `Qe` and `ae` are smooth,
`ae(0) = 0`, and `D_zQe(ae(b), b) = 0` (`crit`, from the criticality of `U_*` at `exp βc(b)`).
-/

@[expose] public section

noncomputable section

open scoped Topology
open Filter

open YMFlow.Lib.SUChart (expSU_mul_neg expSU_neg_mul expSU_zero' logSU_one)
open YMFlow.Lib.Taylor (Fphi torusPhi_eq_Fphi)

namespace YMFlow.M2.Proofs.FixedField.S4

open YMFlow S1

variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ}
variable {K : Construction N ε} {q : ℕ} {W : Fin (q + 1) → LocalAction N c Cj} {Lc : ℕ+}

section Defs

variable (K W) (Ustar : Field (Torus Lc) (SU N) → Field (Torus (K.fineSide Lc)) (SU N))
variable (g g' : Link (Torus Lc)) (u u' : Lie N)

/-- `b₁ (u at g) + b₂ (u' at g')`. -/
def bF (b : ℝ × ℝ) : Field (Torus Lc) (Lie N) := b.1 • atLink g u + b.2 • atLink g' u'

/-- `bch(bF(b), B)`, link by link. -/
def βc (B : Field (Torus Lc) (Lie N)) (b : ℝ × ℝ) : Field (Torus Lc) (Lie N) := Bch (bF g g' u u' b, B)

/-- `Φ(exp(z) U₀, exp βc(b))` in the coordinates of `Fphi`. -/
def Qe (B : Field (Torus Lc) (Lie N)) (p : FE K Lc × (ℝ × ℝ)) : ℝ :=
  Fphi K (W 0) Lc (Bch (iotaF K Lc p.1, Lf K Ustar B), βc g g' u u' B p.2)

/-- The free coordinates of `log(U_*(exp βc(b)) U₀⁻¹)`. -/
def ae (B : Field (Torus Lc) (Lie N)) (b : ℝ × ℝ) : FE K Lc :=
  crd K Lc (Bch (Lf K Ustar (βc g g' u u' B b), -Lf K Ustar B))

end Defs

variable {g g' : Link (Torus Lc)} {u u' : Lie N}
  {Ustar : Field (Torus Lc) (SU N) → Field (Torus (K.fineSide Lc)) (SU N)}
  {H : HaarChart N} {δ C r r' cH : ℝ} {B : Field (Torus Lc) (Lie N)}

/-- The hypotheses at one small coarse field `B`. -/
structure GoodB (K : Construction N ε) (W : Fin (q + 1) → LocalAction N c Cj)
    (Ustar : Field (Torus Lc) (SU N) → Field (Torus (K.fineSide Lc)) (SU N)) (H : HaarChart N)
    (δ C r r' cH : ℝ) (g g' : Link (Torus Lc)) (u u' : Lie N) (B : Field (Torus Lc) (Lie N)) : Prop where
  hN : 0 < N
  hR : Rad K W Lc H δ C
  hT : CritT K (W 0) Lc r r' cH Ustar
  hr : 0 < r
  hcH : 0 < cH
  hrδ2 : 3 * C ^ 2 * r ≤ δ
  hB : ‖B‖ ≤ r' ∧ ‖B‖ ≤ δ
  b0 : βc g g' u u' B 0 = B
  bsm : ContDiffAt ℝ 6 (Bch (N := N) (ι := Link (Torus Lc))) (0, B)
  lsm : ContDiffAt ℝ 6 (Lf K Ustar) B
  ev : ∀ᶠ b in 𝓝 (0 : ℝ × ℝ), ‖βc g g' u u' B b‖ ≤ r' ∧ ‖βc g g' u u' B b‖ ≤ δ ∧
    expField (βc g g' u u' B b) = expMul (bF g g' u u' b) (expField B)

namespace GoodB

variable (hg : GoodB K W Ustar H δ C r r' cH g g' u u' B)
include hg

theorem hrδ : 3 * C * r ≤ δ := by
  have h1 := hg.hR.one_le_C
  have : C * r ≤ C ^ 2 * r := mul_le_mul_of_nonneg_right (by nlinarith) hg.hr.le
  linarith [hg.hrδ2]

theorem sig {A : Field (Torus Lc) (Lie N)} (h1 : ‖A‖ ≤ r') (h2 : ‖A‖ ≤ δ) :
    SigOK K W Ustar A H δ C r r' cH 1 :=
  { hN := hg.hN, hR := hg.hR, hT := hg.hT, hrδ := hg.hrδ, hr := hg.hr
    hσ := by rw [abs_one, one_mul]; exact h1
    hσδ := by rw [abs_one, one_mul]; linarith [hg.hR.δ_pos] }

omit hg in
theorem vs_one (A : Field (Torus Lc) (Lie N)) : Vs A 1 = expField A := by
  simp [Vs]

theorem lf {A : Field (Torus Lc) (Lie N)} (h1 : ‖A‖ ≤ r') (h2 : ‖A‖ ≤ δ) :
    (∀ e, expSU (Lf K Ustar A e) = Ustar (expField A) e) ∧ ‖Lf K Ustar A‖ ≤ r ∧
      ∀ e, inTreeT K.b e → Lf K Ustar A e = 0 := by
  have hs := hg.sig h1 h2
  have hE := fun e => Lfull_exp hs.hR hs.hT hs.hrδ hs.vs e
  have hN' := Lfull_norm hs.hR hs.hT hs.hrδ hs.vs
  have hTr := U0_tree hs.hT hs.vs
  rw [Lfull_one] at hE hN'
  refine ⟨fun e => ?_, hN', fun e he => ?_⟩
  · rw [(hE e).1]; simp [U0, Vs]
  · show logSU (Ustar (expField A) e) = 0
    have := hTr e he
    simp only [U0, Vs, one_smul] at this
    rw [this, logSU_one]

end GoodB

theorem bch_inj (hR : Rad K W Lc H δ C) {X Y : Fld K Lc} (hX : ‖X‖ ≤ δ) (hY : ‖Y‖ ≤ δ)
    (h : ∀ e, expSU (X e) = expSU (Y e)) : X = Y :=
  funext fun e => hR.inj _ _ ((norm_le_pi_norm X e).trans hX) ((norm_le_pi_norm Y e).trans hY) (h e)

theorem norm_pair_le {X Y : Fld K Lc} {a : ℝ} (hX : ‖X‖ ≤ a) (hY : ‖Y‖ ≤ a) :
    ‖((X, Y) : Fld K Lc × Fld K Lc)‖ ≤ a := by
  rw [Prod.norm_def]; exact max_le hX hY

theorem bch_tree {X Y : Fld K Lc} (hX : ∀ e, inTreeT K.b e → X e = 0) (hY : ∀ e, inTreeT K.b e → Y e = 0) :
    ∀ e, inTreeT K.b e → Bch (X, Y) e = 0 := by
  intro e he
  show bchL N (X e, Y e) = 0
  rw [hX e he, hY e he]
  exact bchL_zero

namespace GoodB

variable (hg : GoodB K W Ustar H δ C r r' cH g g' u u' B)
include hg

/-- `Bch(x, -x) = 0` for `‖x‖ ≤ C r`. -/
theorem bch_neg {X : Fld K Lc} (hX : ‖X‖ ≤ C * r) : Bch (X, -X) = 0 := by
  have hC := hg.hR.one_le_C
  have hr := hg.hr
  have hCr : C * r ≤ δ := by nlinarith [hg.hrδ]
  have hp1 : ‖((X, -X) : Fld K Lc × Fld K Lc)‖ ≤ C * r := norm_pair_le hX (by rw [norm_neg]; exact hX)
  have hp : ‖((X, -X) : Fld K Lc × Fld K Lc)‖ ≤ 2 * δ := by linarith [hg.hR.δ_pos]
  refine bch_inj hg.hR ?_ (by rw [norm_zero]; linarith [hg.hR.δ_pos]) fun e => ?_
  · refine (hg.hR.bch_norm_le hp).trans ?_
    have : C * ‖((X, -X) : Fld K Lc × Fld K Lc)‖ ≤ C * (C * r) := mul_le_mul_of_nonneg_left hp1 (by linarith)
    nlinarith [hg.hrδ2]
  · rw [hg.hR.bch_mul _ hp e, Pi.zero_apply, expSU_zero']
    exact expSU_mul_neg (X e)

theorem ev_all : ∀ᶠ b in 𝓝 (0 : ℝ × ℝ), ‖βc g g' u u' B b‖ ≤ r' ∧ ‖βc g g' u u' B b‖ ≤ δ ∧
    expField (βc g g' u u' B b) = expMul (bF g g' u u' b) (expField B) ∧
    Bch (iotaF K Lc (ae K Ustar g g' u u' B b), Lf K Ustar B) = Lf K Ustar (βc g g' u u' B b) ∧
    ‖iotaF K Lc (ae K Ustar g g' u u' B b)‖ ≤ C * r := by
  filter_upwards [hg.ev] with b ⟨h1, h2, h3⟩
  refine ⟨h1, h2, h3, ?_⟩
  set A := βc g g' u u' B b
  obtain ⟨hAe, hAn, hAt⟩ := hg.lf h1 h2
  obtain ⟨hBe, hBn, hBt⟩ := hg.lf hg.hB.1 hg.hB.2
  set X := Bch (Lf K Ustar A, -Lf K Ustar B) with hXdef
  have hXt : ∀ e, inTreeT K.b e → X e = 0 :=
    bch_tree hAt fun e he => by rw [Pi.neg_apply, hBt e he, neg_zero]
  have hι : iotaF K Lc (ae K Ustar g g' u u' B b) = X := iotaF_crd hXt
  have hC := hg.hR.one_le_C
  have hr := hg.hr
  have hp1 : ‖((Lf K Ustar A, -Lf K Ustar B) : Fld K Lc × Fld K Lc)‖ ≤ r :=
    norm_pair_le hAn (by rw [norm_neg]; exact hBn)
  have hp1' : ‖((Lf K Ustar A, -Lf K Ustar B) : Fld K Lc × Fld K Lc)‖ ≤ 2 * δ := by
    nlinarith [hg.hrδ]
  have hXn : ‖X‖ ≤ C * r :=
    (hg.hR.bch_norm_le hp1').trans (mul_le_mul_of_nonneg_left hp1 (by linarith))
  rw [hι]
  refine ⟨?_, hXn⟩
  have hp2 : ‖((X, Lf K Ustar B) : Fld K Lc × Fld K Lc)‖ ≤ C * r :=
    norm_pair_le hXn (hBn.trans (by nlinarith))
  have hp2' : ‖((X, Lf K Ustar B) : Fld K Lc × Fld K Lc)‖ ≤ 2 * δ := by nlinarith [hg.hrδ]
  refine bch_inj hg.hR ?_ (by nlinarith [hg.hrδ]) fun e => ?_
  · refine (hg.hR.bch_norm_le hp2').trans ?_
    have : C * ‖((X, Lf K Ustar B) : Fld K Lc × Fld K Lc)‖ ≤ C * (C * r) :=
      mul_le_mul_of_nonneg_left hp2 (by linarith)
    nlinarith [hg.hrδ2]
  · rw [hg.hR.bch_mul _ hp2' e, hXdef, hg.hR.bch_mul _ hp1' e]
    dsimp only
    rw [Pi.neg_apply, mul_assoc,
      expSU_neg_mul (Lf K Ustar B e), mul_one]

theorem ae_zero : ae K Ustar g g' u u' B 0 = 0 := by
  have hL : Lf K Ustar (βc g g' u u' B 0) = Lf K Ustar B := by rw [hg.b0]
  unfold ae
  have hBn := (hg.lf hg.hB.1 hg.hB.2).2.1
  rw [hL, hg.bch_neg (hBn.trans (le_mul_of_one_le_left hg.hr.le hg.hR.one_le_C))]
  ext q; simp [crd]

theorem Gc_eq : ∀ᶠ b in 𝓝 (0 : ℝ × ℝ),
    Gc K W Ustar (βc g g' u u' B b) = Qe K W Ustar g g' u u' B (ae K Ustar g g' u u' B b, b) := by
  filter_upwards [hg.ev_all] with b ⟨h1, h2, _, h4, _⟩
  unfold Qe
  rw [h4, ← torusPhi_eq_Fphi]
  unfold Gc
  congr 1
  funext e
  exact ((hg.lf h1 h2).1 e).symm

end GoodB

/-- `crd` as a continuous linear map. -/
def crdL (K : Construction N ε) (Lc : ℕ+) : Fld K Lc →L[ℝ] FE K Lc :=
  LinearMap.toContinuousLinearMap
    { toFun := crd K Lc
      map_add' := fun A A' => by ext q; simp [crd, inner_add_right]
      map_smul' := fun t A => by ext q; simp [crd, inner_smul_right] }

namespace GoodB

variable (hg : GoodB K W Ustar H δ C r r' cH g g' u u' B)
include hg

omit hg in
theorem bFL_contDiff : ContDiff ℝ 6 (bF g g' u u') := by
  unfold bF; fun_prop

theorem βc_smooth : ContDiffAt ℝ 6 (βc g g' u u' B) 0 := by
  have hb : bF g g' u u' (0 : ℝ × ℝ) = 0 := by simp [bF]
  have h := hg.bsm
  rw [← hb] at h
  show ContDiffAt ℝ 6 (fun b => Bch (bF g g' u u' b, B)) 0
  exact cdComp h ((GoodB.bFL_contDiff.contDiffAt).prodMk contDiffAt_const) rfl

theorem Qe_smooth : ContDiffAt ℝ 6 (Qe K W Ustar g g' u u' B) 0 := by
  have hC := hg.hR.one_le_C
  have hr := hg.hr
  obtain ⟨-, hBn, -⟩ := hg.lf hg.hB.1 hg.hB.2
  have hp : ‖((iotaF K Lc 0, Lf K Ustar B) : Fld K Lc × Fld K Lc)‖ ≤ 2 * δ := by
    rw [map_zero]; exact norm_pair_le (by rw [norm_zero]; linarith [hg.hR.δ_pos]) (by nlinarith [hg.hrδ])
  have hfine : ContDiffAt ℝ 6 (fun p : FE K Lc × (ℝ × ℝ) => Bch (iotaF K Lc p.1, Lf K Ustar B)) 0 :=
    cdComp (hg.hR.bch_smooth _ hp) (((iotaF K Lc).contDiff.comp contDiff_fst).contDiffAt.prodMk
      contDiffAt_const) (by simp)
  have hcoarse : ContDiffAt ℝ 6 (fun p : FE K Lc × (ℝ × ℝ) => βc g g' u u' B p.2) 0 :=
    cdComp hg.βc_smooth contDiffAt_snd (by simp)
  have hw : ‖((Bch (iotaF K Lc 0, Lf K Ustar B), βc g g' u u' B 0) :
      Fld K Lc × Field (Torus Lc) (Lie N))‖ ≤ 2 * δ := by
    rw [Prod.norm_def, hg.b0]
    refine max_le ?_ (by linarith [hg.hB.2, hg.hR.δ_pos])
    refine (hg.hR.bch_norm_le hp).trans ?_
    have : ‖((iotaF K Lc 0, Lf K Ustar B) : Fld K Lc × Fld K Lc)‖ ≤ r := by
      rw [map_zero]; exact norm_pair_le (by rw [norm_zero]; exact hr.le) hBn
    nlinarith [hg.hrδ2, norm_nonneg ((iotaF K Lc 0, Lf K Ustar B) : Fld K Lc × Fld K Lc)]
  show ContDiffAt ℝ 6 (fun p : FE K Lc × (ℝ × ℝ) =>
    Fphi K (W 0) Lc ((fun p : FE K Lc × (ℝ × ℝ) =>
      (Bch (iotaF K Lc p.1, Lf K Ustar B), βc g g' u u' B p.2)) p)) 0
  exact cdComp (hg.hR.phi_smooth _ hw) (hfine.prodMk hcoarse) rfl

theorem ae_smooth : ContDiffAt ℝ 6 (ae K Ustar g g' u u' B) 0 := by
  obtain ⟨-, hBn, -⟩ := hg.lf hg.hB.1 hg.hB.2
  have hC := hg.hR.one_le_C
  have hl : ContDiffAt ℝ 6 (fun b => Lf K Ustar (βc g g' u u' B b)) 0 :=
    cdComp hg.lsm hg.βc_smooth hg.b0
  have hp : ‖((Lf K Ustar (βc g g' u u' B 0), -Lf K Ustar B) : Fld K Lc × Fld K Lc)‖ ≤ 2 * δ := by
    rw [hg.b0]
    exact norm_pair_le (by nlinarith [hg.hrδ, hg.hr]) (by rw [norm_neg]; nlinarith [hg.hrδ, hg.hr])
  have h1 : ContDiffAt ℝ 6 (fun b => Bch (Lf K Ustar (βc g g' u u' B b), -Lf K Ustar B)) 0 :=
    cdComp (hg.hR.bch_smooth _ hp) (hl.prodMk contDiffAt_const) rfl
  show ContDiffAt ℝ 6 (fun b => crdL K Lc (Bch (Lf K Ustar (βc g g' u u' B b), -Lf K Ustar B))) 0
  exact cdComp (crdL K Lc).contDiff.contDiffAt h1 rfl

/-- **Criticality** in the coordinates at `U₀`. -/
theorem crit : ∀ᶠ b in 𝓝 (0 : ℝ × ℝ),
    fderiv ℝ (fun z => Qe K W Ustar g g' u u' B (z, b)) (ae K Ustar g g' u u' B b) = 0 := by
  filter_upwards [hg.ev_all] with b ⟨h1, h2, h3, h4, h5⟩
  set A := βc g g' u u' B b
  set a := ae K Ustar g g' u u' B b
  have hs := hg.sig h1 h2
  have hC := hg.hR.one_le_C
  have hr := hg.hr
  obtain ⟨hAe, -, -⟩ := hg.lf h1 h2
  obtain ⟨-, hBn, -⟩ := hg.lf hg.hB.1 hg.hB.2
  -- the coordinate change `z ↦ bch(z, -a)`
  set Y' : FE K Lc → Fld K Lc := fun z => Bch (iotaF K Lc z, -iotaF K Lc a) with hY'
  have hnear : ∀ z, ‖iotaF K Lc z‖ ≤ 2 * C * r →
      Qe K W Ustar g g' u u' B (z, b) = PsiS K W Ustar A 1 (Y' z) := by
    intro z hz
    have hp : ‖((iotaF K Lc z, -iotaF K Lc a) : Fld K Lc × Fld K Lc)‖ ≤ 2 * C * r :=
      norm_pair_le hz (by rw [norm_neg]; nlinarith)
    have hp' : ‖((iotaF K Lc z, -iotaF K Lc a) : Fld K Lc × Fld K Lc)‖ ≤ 2 * δ := by
      nlinarith [hg.hrδ]
    have hYn : ‖Y' z‖ ≤ δ := by
      refine (hg.hR.bch_norm_le hp').trans ?_
      have : C * ‖((iotaF K Lc z, -iotaF K Lc a) : Fld K Lc × Fld K Lc)‖ ≤ C * (2 * C * r) :=
        mul_le_mul_of_nonneg_left hp (by linarith)
      nlinarith [hg.hrδ2]
    rw [← hs.phi_eq hYn]
    unfold Qe
    rw [← torusPhi_eq_Fphi, GoodB.vs_one]
    congr 1
    funext e
    have hq : ‖((iotaF K Lc z, Lf K Ustar B) : Fld K Lc × Fld K Lc)‖ ≤ 2 * δ :=
      norm_pair_le (by nlinarith [hg.hrδ]) (by nlinarith [hg.hrδ])
    have hq2 : ‖((iotaF K Lc a, Lf K Ustar B) : Fld K Lc × Fld K Lc)‖ ≤ 2 * δ :=
      norm_pair_le (by nlinarith [hg.hrδ]) (by nlinarith [hg.hrδ])
    simp only [expField, expMul, U0, Vs, one_smul]
    rw [hg.hR.bch_mul _ hq e, hg.hR.bch_mul _ hp' e, ← hAe e, ← h4, hg.hR.bch_mul _ hq2 e]
    dsimp only
    rw [Pi.neg_apply]
    rw [mul_assoc, ← mul_assoc (expSU (-iotaF K Lc a e)), expSU_neg_mul (iotaF K Lc a e), one_mul]
  have hev : (fun z => Qe K W Ustar g g' u u' B (z, b)) =ᶠ[𝓝 a] fun z => PsiS K W Ustar A 1 (Y' z) := by
    have hc : ContinuousAt (fun z => ‖iotaF K Lc z‖) a := (iotaF K Lc).continuous.norm.continuousAt
    have hlt : ‖iotaF K Lc a‖ < 2 * C * r := by nlinarith
    filter_upwards [hc.eventually (gt_mem_nhds hlt)] with z hz
    exact hnear z hz.le
  rw [hev.fderiv_eq]
  -- the chain rule
  have hpa : ‖((iotaF K Lc a, -iotaF K Lc a) : Fld K Lc × Fld K Lc)‖ ≤ 2 * δ :=
    norm_pair_le (by nlinarith [hg.hrδ]) (by rw [norm_neg]; nlinarith [hg.hrδ])
  have hYd : HasFDerivAt Y' (fderiv ℝ Y' a) a := by
    have hc : ContDiffAt ℝ 6 (fun z => Bch ((fun z => (iotaF K Lc z, -iotaF K Lc a)) z)) a :=
      cdComp (hg.hR.bch_smooth _ hpa) (((iotaF K Lc).contDiff.contDiffAt).prodMk contDiffAt_const) rfl
    exact (hc.differentiableAt (by norm_num)).hasFDerivAt
  have hY0 : Y' a = 0 := hg.bch_neg h5
  have hPd : HasFDerivAt (PsiS K W Ustar A 1) (fderiv ℝ (PsiS K W Ustar A 1) (Y' a)) (Y' a) := by
    rw [hY0]; exact (hs.smooth.differentiableAt (by norm_num)).hasFDerivAt
  show fderiv ℝ (PsiS K W Ustar A 1 ∘ Y') a = 0
  rw [(hPd.comp a hYd).fderiv]
  ext w
  simp only [ContinuousLinearMap.comp_apply, _root_.zero_apply]
  -- the derivative of `Y'` vanishes on the tree
  have htree : ∀ e, inTreeT K.b e → fderiv ℝ Y' a w e = 0 := by
    intro e he
    have h1 := (hasFDerivAt_pi'.1 hYd) e
    have hconst : (fun z => Y' z e) = fun _ => (0 : Lie N) := by
      funext z
      exact bch_tree (fun e he => iotaF_tree K Lc z he)
        (fun e he => by rw [Pi.neg_apply, iotaF_tree K Lc a he, neg_zero]) e he
    rw [hconst] at h1
    have h2 := h1.unique (hasFDerivAt_const (0 : Lie N) a)
    have := congrArg (fun L => L w) h2
    simpa using this
  rw [hY0, ← iotaF_crd htree]
  exact hs.fderiv_iota _

end GoodB

end YMFlow.M2.Proofs.FixedField.S4
