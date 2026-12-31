module

public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Data.Int.Lemmas
public import YMFlow.M1.Statements.Basics
public import YMFlow.M1.Statements.Facts
public import YMFlow.M1.Statements.Kernels
public import YMFlow.M1.Statements.Laws
public import YMFlow.M1.Statements.OneStep
public import YMFlow.Lib.LatticeSym.LatticeSym01
public import YMFlow.Lib.Misc.Misc07
public import YMFlow.Lib.Misc.Misc10
public import YMFlow.Lib.OneStep.OneStep01
public import YMFlow.Lib.OneStep.OneStep04
public import YMFlow.Lib.SUChart.SUChart01
public import YMFlow.Lib.SUChart.SUChart02
public import YMFlow.Lib.SUChart.SUChart03
public import YMFlow.Lib.SUChart.SUChart06
public import YMFlow.Lib.SUChart.SUChart07
public import YMFlow.Lib.Series.Series03
public import YMFlow.Lib.Taylor.Taylor01

/-!
# YMFlow.Lib.OneStep.OneStep05

Library subject `OneStep`: canonical copies of declarations that two or more proofs of M1, M2, M3 had copied,
moved here unchanged except for their names. Sources:

- `YMFlow.M1.Proofs.Normal.WHess4`
- `YMFlow.M1.Proofs.Data.WBound`
- `YMFlow.M1.Proofs.Normal.WHess5`
- `YMFlow.M1.Proofs.Data.Realize`
- `YMFlow.M1.Proofs.Data.WEvery`
- `YMFlow.M1.Proofs.Normal.WHess6`
- `YMFlow.M2.Proofs.LaplaceRadius.WHess`
- `YMFlow.M1.Proofs.Fluctuation.PartIV`
- `YMFlow.M1.Proofs.Normal.WBound`
- `YMFlow.M1.Proofs.Sbar.Mix`
- `YMFlow.M1.Proofs.Normal.WHess1`
- `YMFlow.M1.Proofs.Normal.Chart`
- `YMFlow.M1.Proofs.Normal.Form`
- `YMFlow.M1.Proofs.Normal.Family`
- `YMFlow.M1.Proofs.Normal.WSmooth`
- `YMFlow.M1.Proofs.Normal.WHess2`
- `YMFlow.M1.Proofs.Normal.WHess3`
- `YMFlow.M1.Proofs.Tail.Wsum`
- `YMFlow.M1.Proofs.Normal.Center`
- `YMFlow.M1.Proofs.Fluctuation.Decay`
- `YMFlow.M1.Proofs.Data.Comp`
- `YMFlow.M1.Proofs.Data.Inst`
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.OneStep

open NormedSpace
open scoped Matrix.Norms.Frobenius
open YMFlow
variable {N : ℕ}

theorem curl_unitField_eq (l : Link ℤ) (p : Plaq ℤ) :
    curl (unitField l) p = (if p.links 0 = l then 1 else 0) + (if p.links 1 = l then 1 else 0) -
      (if p.links 2 = l then 1 else 0) - (if p.links 3 = l then 1 else 0) := by
  have h' : curl (unitField l) p = unitField l (p.links 0) + unitField l (p.links 1) -
      unitField l (p.links 2) - unitField l (p.links 3) := rfl
  rw [h']
  simp only [unitField_apply]

theorem Sv_Tp_single (p : Plaq ℤ) (l : Link ℤ) (hl : l ∈ linkOf p) (X' : Lie N) :
    Sv (Tp p (Pi.single ⟨l, hl⟩ X' : (linkOf p) → Lie N)) = curl (unitField l) p • X' := by
  have hk : ∀ k : Fin 4, Tp p (Pi.single ⟨l, hl⟩ X' : (linkOf p) → Lie N) k =
      if p.links k = l then X' else 0 := fun k => by
    rw [Tp_apply, Pi.single_apply]
    simp
  rw [curl_unitField_eq]
  simp only [Sv, hk]
  split_ifs <;> module

theorem curl_unitField_of_not_mem (l : Link ℤ) (p : Plaq ℤ) (h : l ∉ linkOf p) :
    curl (unitField l) p = 0 := by
  rw [curl_unitField_eq]
  have : ∀ k, p.links k ≠ l := fun k hk => h (hk ▸ links_mem p k)
  simp [this]

end YMFlow.Lib.OneStep

namespace YMFlow.Lib.OneStep

open scoped ENNReal
open YMFlow
variable {N : ℕ}

/-- The constant of `W_sum_le`. -/
def CW (c0 Cm D : ℝ) (j : ℕ) (R' Cjk : ℝ) : ℝ :=
  Mconst 1 Cm j * ((j + 1 : ℕ) : ℝ) * 64 * ((2 * (D + 4 * (j : ℝ) + 4) / c0) ^ (D + 4 * (j : ℝ) + 4) *
    Real.exp (c0 / 2)) * Real.exp (-(c0 * R') / 2) * Cjk

theorem enorm_le_dirDerivSup {R : Type} [CommRing R] [DecidableEq R] {j : ℕ} (F : Field R (Lie N) → ℝ) (A : Field R (Lie N))
    (es : Fin j → Link R) (Xs : Fin j → Lie N) (hXs : ∀ i, ‖Xs i‖ ≤ 1) :
    ‖dirDeriv F A es Xs‖ₑ ≤ dirDerivSup F A es := by
  rw [enorm_eq_nnnorm]
  exact le_iSup₂ (f := fun (Xs : Fin j → Lie N) (_ : ∀ i, ‖Xs i‖ ≤ 1) =>
    (‖dirDeriv F A es Xs‖₊ : ℝ≥0∞)) Xs hXs

theorem enorm_le_tsum_of_formal {R : Type} [CommRing R] [DecidableEq R] {j : ℕ} (d : Decomp R N)
    (A : Field R (Lie N)) (es : Fin j → Link R) (Xs : Fin j → Lie N) (hXs : ∀ i, ‖Xs i‖ ≤ 1)
    {z : ℝ} (hz : d.FormalDeriv A es Xs z) :
    ‖z‖ₑ ≤ ∑' i, dirDerivSup (d.term i) A es := by
  rw [← hz.tsum_eq]
  exact enorm_tsum_le_tsum_enorm.trans (ENNReal.tsum_le_tsum fun i =>
    enorm_le_dirDerivSup _ A es Xs hXs)

end YMFlow.Lib.OneStep

namespace YMFlow.Lib.OneStep

open NormedSpace
open scoped Matrix.Norms.Frobenius
open YMFlow
variable {N : ℕ}

abbrev PI := {ij : Dir × Dir // ij.1 < ij.2}

theorem dep_canon (X : Finset (Link ℤ)) :
    DependsOn (canonicalWilsonTerm (N := N) X) (X : Set (Link ℤ)) := by
  rw [canon_eq_fam]
  exact dependsOn_fam _ _ (fun ij => dependsOn_wilsonCoverTerm _) X

end YMFlow.Lib.OneStep

namespace YMFlow.Lib.OneStep

open scoped ENNReal
open YMFlow
variable {N : ℕ}

theorem supDeriv_zero_fn {S : Type} [CommRing S] [DecidableEq S] (T : Finset (Link S)) (l : ℕ) :
    supDeriv (fun _ : Field S (SU N) => (0 : ℝ)) T l = 0 := by
  unfold supDeriv derivX chart
  simp only [iteratedFDeriv_fun_zero]
  refine iSup_eq_bot.2 fun _ => ?_
  exact ENNReal.coe_eq_zero.2 (NNReal.eq (by simp [ContinuousMultilinearMap.opNorm_zero]))

/-- The first half: the sums of `supDeriv` over the terms. -/
theorem E_fin {L : ℕ+} (e : Finset (Link ℤ) → Field ℤ (SU N) → ℝ)
    (hempty : ∀ V, e ∅ V = 0) {c ℓ' τ B : ℝ} (hτ : 0 < τ) (hc : 0 ≤ c)
    (hfam : ∀ (f : Link (Torus L)) (l : ℕ), l ≤ 6 →
      (∑ x : Pt (Torus L), ∑' Y : Finset (Link ℤ), if f ∈ torusImage x Y then
        ENNReal.ofReal (Real.exp (c * sdiam Y / ℓ' ^ 2) * τ ^ l) *
          supDeriv (torusTerm (e Y) x) (torusImage x Y) l else 0) ≤ ENNReal.ofReal B)
    {l : ℕ} (hl : l ≤ 6) :
    ∑' i : Pt (Torus L) × Finset (Link ℤ), supDeriv (torusTerm (e i.2) i.1) (torusImage i.1 i.2) l ≠ ⊤ := by
  classical
  have hpt : ∀ i : Pt (Torus L) × Finset (Link ℤ),
      supDeriv (torusTerm (e i.2) i.1) (torusImage i.1 i.2) l ≤
        ∑ f : Link (Torus L), ENNReal.ofReal (τ ^ l)⁻¹ * (if f ∈ torusImage i.1 i.2 then
          ENNReal.ofReal (Real.exp (c * sdiam i.2 / ℓ' ^ 2) * τ ^ l) *
            supDeriv (torusTerm (e i.2) i.1) (torusImage i.1 i.2) l else 0) := by
    intro i
    by_cases hY : i.2 = ∅
    · have h0 : torusTerm (e i.2) i.1 = fun _ => 0 := by
        funext V; rw [hY]; exact hempty _
      rw [h0, supDeriv_zero_fn]; exact bot_le
    · obtain ⟨f₀, hf₀⟩ : (torusImage i.1 i.2).Nonempty := by
        rw [torusImage, Finset.image_nonempty]
        exact Finset.nonempty_iff_ne_empty.2 hY
      refine le_trans ?_ (Finset.single_le_sum (f := fun f : Link (Torus L) =>
        ENNReal.ofReal (τ ^ l)⁻¹ * (if f ∈ torusImage i.1 i.2 then
          ENNReal.ofReal (Real.exp (c * sdiam i.2 / ℓ' ^ 2) * τ ^ l) *
            supDeriv (torusTerm (e i.2) i.1) (torusImage i.1 i.2) l else 0))
        (fun _ _ => bot_le) (Finset.mem_univ f₀))
      rw [if_pos hf₀, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
      have h1 : (1 : ℝ) ≤ (τ ^ l)⁻¹ * (Real.exp (c * sdiam i.2 / ℓ' ^ 2) * τ ^ l) := by
        have hτl : 0 < τ ^ l := by positivity
        have : 1 ≤ Real.exp (c * sdiam i.2 / ℓ' ^ 2) := Real.one_le_exp (by positivity)
        calc (1 : ℝ) ≤ Real.exp (c * sdiam i.2 / ℓ' ^ 2) := this
          _ = (τ ^ l)⁻¹ * (Real.exp (c * sdiam i.2 / ℓ' ^ 2) * τ ^ l) := by field_simp
      calc _ = ENNReal.ofReal 1 * supDeriv (torusTerm (e i.2) i.1) (torusImage i.1 i.2) l := by simp
        _ ≤ _ := mul_le_mul' (ENNReal.ofReal_le_ofReal h1) le_rfl
  refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hpt)
  rw [Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
  refine ENNReal.sum_ne_top.2 fun f _ => ?_
  rw [ENNReal.tsum_mul_left, tsum_pt_prod]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hfam f l hl))

def CWtot (c0 Cm : ℝ) (Cj : ℕ → ℝ) : ℝ := ∑ j ∈ Finset.range 6, |CW c0 Cm 0 j 0 (Cj (j + 1))|

theorem CWtot_nonneg (c0 Cm : ℝ) (Cj : ℕ → ℝ) : 0 ≤ CWtot c0 Cm Cj :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem CW_le_tot (c0 Cm : ℝ) (Cj : ℕ → ℝ) {j : ℕ} (hj : j < 6) :
    CW c0 Cm 0 j 0 (Cj (j + 1)) ≤ CWtot c0 Cm Cj :=
  (le_abs_self _).trans (Finset.single_le_sum (f := fun j => |CW c0 Cm 0 j 0 (Cj (j + 1))|)
    (fun _ _ => abs_nonneg _) (Finset.mem_range.2 hj))

theorem CW_R (c0 Cm D : ℝ) (j : ℕ) (R' Cjk : ℝ) :
    CW c0 Cm D j R' Cjk = CW c0 Cm D j 0 Cjk * Real.exp (-(c0 * R') / 2) := by
  unfold CW
  simp only [mul_zero, neg_zero, zero_div, Real.exp_zero, mul_one]
  ring

end YMFlow.Lib.OneStep

namespace YMFlow.Lib.OneStep

open NormedSpace
open scoped Matrix.Norms.Frobenius
open YMFlow
variable {N : ℕ}

/-- The plaquette coefficient. -/
def Qf (e e' : Link ℤ) (c : ℝ) (q : Plaq ℤ) : ℝ :=
  curl (unitField e) q * curl (unitField e') q * c

theorem Qf_eq_zero {e e' : Link ℤ} (c : ℝ) {q : Plaq ℤ} (h : q ∉ plaqAround {e}) :
    Qf e e' c q = 0 := by
  simp [Qf, curl_unitField_eq_zero h]

theorem summable_Qf (e e' : Link ℤ) (c : ℝ) (ij : PI) :
    Summable fun x : Pt ℤ => Qf e e' c (x, ij) := by
  refine summable_of_ne_finset_zero (s := (plaqAround {e}).image Prod.fst) fun x hx => ?_
  refine Qf_eq_zero c fun h => hx (Finset.mem_image.2 ⟨_, h, rfl⟩)

/-- The embedding of the points in the index set at the plaquette type `ij`. -/
def ιj (ij : PI) (x : Pt ℤ) : Pt ℤ × Finset (Link ℤ) :=
  (x, linkOf (((0 : Pt ℤ), ij) : Plaq ℤ))

theorem ιj_injective (ij : PI) : Function.Injective (ιj ij) := fun x y h => by
  simpa [ιj] using congrArg Prod.fst h

theorem ite_Qf_zero (e e' : Link ℤ) (c : ℝ) (ij : PI) :
    ∀ t ∉ Set.range (ιj ij), (if linkOf (((0 : Pt ℤ), ij) : Plaq ℤ) = t.2 then
      Qf e e' c (t.1, ij) else 0) = 0 := by
  intro t ht
  rw [if_neg]
  intro h
  exact ht ⟨t.1, by simp [ιj, h]⟩

theorem tsum_ite_Qf (e e' : Link ℤ) (c : ℝ) (ij : PI) :
    ∑' t : Pt ℤ × Finset (Link ℤ),
        (if linkOf (((0 : Pt ℤ), ij) : Plaq ℤ) = t.2 then Qf e e' c (t.1, ij) else 0) =
      ∑' x : Pt ℤ, Qf e e' c (x, ij) := by
  rw [← (ιj_injective ij).tsum_eq (f := fun t : Pt ℤ × Finset (Link ℤ) =>
    if linkOf (((0 : Pt ℤ), ij) : Plaq ℤ) = t.2 then Qf e e' c (t.1, ij) else 0)
    (fun t ht => by by_contra h; exact ht (ite_Qf_zero e e' c ij t h))]
  refine tsum_congr fun x => ?_
  simp [ιj]

theorem summable_ite_Qf (e e' : Link ℤ) (c : ℝ) (ij : PI) :
    Summable fun t : Pt ℤ × Finset (Link ℤ) =>
        (if linkOf (((0 : Pt ℤ), ij) : Plaq ℤ) = t.2 then Qf e e' c (t.1, ij) else 0) := by
  rw [← (ιj_injective ij).summable_iff (ite_Qf_zero e e' c ij)]
  simpa [Function.comp_def, ιj] using summable_Qf e e' c ij

theorem tsum_Qf (e e' : Link ℤ) (c : ℝ) :
    ∑' q : Plaq ℤ, Qf e e' c q = ∑ ij : PI, ∑' x : Pt ℤ, Qf e e' c (x, ij) := by
  have hs : Summable fun q : Plaq ℤ => Qf e e' c q :=
    summable_of_ne_finset_zero (s := plaqAround {e}) fun q hq => Qf_eq_zero c hq
  have h1 : ∑' q : Pt ℤ × PI, Qf e e' c q = ∑' ij : PI, ∑' x : Pt ℤ, Qf e e' c (x, ij) := by
    rw [← (Equiv.prodComm PI (Pt ℤ)).tsum_eq]
    exact Summable.tsum_prod ((Equiv.prodComm PI (Pt ℤ)).summable_iff.2 hs)
  rw [show (∑' q : Plaq ℤ, Qf e e' c q) = ∑' q : Pt ℤ × PI, Qf e e' c q from rfl, h1]
  exact tsum_fintype _

end YMFlow.Lib.OneStep

namespace YMFlow.Lib.OneStep

variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

theorem psi_eq_chart (W : LocalTerms N c Cj) (L : ℕ+) :
    (fun A : Field (Torus L) (Lie N) => W.onTorus (expField A)) =
      chart (torusSum W.a (L := L)) Finset.univ 1 ∘ YMFlow.Lib.Misc.iotaU L := by
  funext A
  rw [LocalTerms.onTorus_eq_torusSum]
  unfold chart
  simp only [Function.comp_apply]
  congr 1
  funext g
  have : extendZero (Finset.univ : Finset (Link (Torus L))) (YMFlow.Lib.Misc.iotaU L A) = A := by
    funext e
    simp [extendZero, YMFlow.Lib.Misc.iotaU]
  simp [expMul, expField, this]

end YMFlow.Lib.OneStep

namespace YMFlow.Lib.OneStep

open YMFlow

/-- Weighted row sums. -/
def WRow (X : Kern) (β S : ℝ) : Prop :=
  ∀ e, Summable (fun e' => Real.exp (β * ldist e e') * |X e e'|) ∧
    ∑' e', Real.exp (β * ldist e e') * |X e e'| ≤ S

end YMFlow.Lib.OneStep

namespace YMFlow.Lib.OneStep

open Filter Topology
open YMFlow

theorem normSq_h (t : ℝ) : Complex.normSq (Complex.exp (Complex.I * (t : ℂ)) - 1) =
    2 - 2 * Real.cos t := by
  rw [Complex.normSq_apply]
  have h1 : Complex.exp (Complex.I * (t : ℂ)) = (Real.cos t : ℂ) + (Real.sin t : ℂ) * Complex.I := by
    rw [mul_comm, Complex.exp_mul_I]
    simp [Complex.ofReal_cos, Complex.ofReal_sin]
  rw [h1]
  simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
    mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, Complex.one_re, add_zero,
    Complex.sub_im, Complex.add_im, Complex.mul_im, zero_add, Complex.one_im]
  nlinarith [Real.sin_sq_add_cos_sq t]

end YMFlow.Lib.OneStep

namespace YMFlow.Lib.OneStep

open YMFlow
open scoped ENNReal NNReal
variable {N : ℕ} {L : ℕ+}

theorem apply_th (σ : PointSym) (s x : Pt (Torus L)) :
    (⟨σ.1, σ.2, s⟩ : Sym (Torus L)).apply x = YMFlow.Lib.LatticeSym.ap σ x + s := by
  funext k
  simp [Sym.apply, Sym.sgn, YMFlow.Lib.LatticeSym.ap_def]

theorem translate_pull_Th (t : Pt (Torus L)) (σ : PointSym) (U : Field (Torus L) (SU N)) :
    translate t ((σ.toSym : Sym (Torus L)).pull U) = (Th L (t, σ)).pull U := by
  funext ⟨y, i⟩
  have h1 : (σ.toSym : Sym (Torus L)).applyLink (y + t, i) =
      if σ.2 (σ.1 i) then ((YMFlow.Lib.LatticeSym.ap σ (y + t) - unit (σ.1 i), σ.1 i), false) else ((YMFlow.Lib.LatticeSym.ap σ (y + t), σ.1 i), true) :=
    YMFlow.Lib.LatticeSym.applyLink_gen σ (y + t) i
  have h2 : (Th L (t, σ)).applyLink (y, i) =
      if σ.2 (σ.1 i) then ((YMFlow.Lib.LatticeSym.ap σ y + YMFlow.Lib.LatticeSym.ap σ t - unit (σ.1 i), σ.1 i), false)
      else ((YMFlow.Lib.LatticeSym.ap σ y + YMFlow.Lib.LatticeSym.ap σ t, σ.1 i), true) := by
    simp only [Th, Sym.applyLink, apply_th]
  show (σ.toSym : Sym (Torus L)).pull U (y + t, i) = (Th L (t, σ)).pull U (y, i)
  simp only [Sym.pull, h1, h2, YMFlow.Lib.LatticeSym.ap_add]

end YMFlow.Lib.OneStep

namespace YMFlow.Lib.OneStep

open YMFlow
open scoped ENNReal NNReal
variable {N : ℕ} {L : ℕ+}
variable {c C : ℝ} {Cj : ℕ → ℝ} {α : ℝ} {H : Field (Torus L) (SU N) → ℝ}
  (d : AdmissibleData N c C Cj L α H)

theorem card_g : (Fintype.card (Pt (Torus L) × PointSym) : ℝ) = (L : ℕ) ^ 4 * 384 := by
  rw [Fintype.card_prod, card_pointSym]
  simp [Pt, Torus, ZMod.card]

theorem fac_mul_card : fac L * (Fintype.card (Pt (Torus L) × PointSym) : ℝ) = 1 := by
  unfold fac
  rw [card_g, card_pointSym]
  have : ((L : ℕ) : ℝ) ≠ 0 := by exact_mod_cast L.ne_zero
  push_cast
  field_simp

theorem Em_avg (V : Field (Torus L) (SU N)) :
    ∑ X, d.E X V = fac L * ∑ g : Pt (Torus L) × PointSym, ∑ X, d.E X ((Th L g).pull V) := by
  have h : ∀ g : Pt (Torus L) × PointSym, ∑ X, d.E X ((Th L g).pull V) = ∑ X, d.E X V :=
    fun g => d.E_inv.2 (Th L g) V
  simp_rw [h]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc, fac_mul_card, one_mul]

theorem Gfun_eq (V : Field (Torus L) (SU N)) :
    ∑ X, d.E X V - fac L * ∑ t : Pt (Torus L), ∑ σ : PointSym, ∑ X ∈ Finset.univ.filter (Ret L α),
        d.E X (translate t ((σ.toSym : Sym (Torus L)).pull V)) = Gfun d V := by
  rw [Em_avg d V]
  unfold Gfun
  rw [Finset.sum_product, ← mul_sub]
  congr 1
  simp_rw [translate_pull_Th]
  have hF2 : ∑ t : Pt (Torus L), ∑ σ : PointSym, ∑ X ∈ Finset.univ.filter (Ret L α),
      d.E X ((Th L (t, σ)).pull V) = ∑ g : Pt (Torus L) × PointSym,
        ∑ X ∈ Finset.univ.filter (Ret L α), d.E X ((Th L g).pull V) :=
    (Fintype.sum_prod_type (f := fun g : Pt (Torus L) × PointSym =>
      ∑ X ∈ Finset.univ.filter (Ret L α), d.E X ((Th L g).pull V))).symm
  rw [hF2, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun g _ => ?_
  unfold Om
  rw [← Finset.sum_filter_not_add_sum_filter (Finset.univ : Finset (Finset (Link (Torus L)))) (Ret L α)]
  ring

end YMFlow.Lib.OneStep

namespace YMFlow.Lib.OneStep

open YMFlow
open scoped ENNReal NNReal
variable {N : ℕ} {L : ℕ+}

theorem S_sub_Sbar {ε : ℝ} {K : Construction N ε} (F : Flow K) (m : ℕ) (hm : F.Def m)
    (V : Field (Torus (F.side m)) (SU N)) :
    F.S m hm V - F.Sbar m hm V = Gfun (F.adm m hm) V := by
  have h := Gfun_eq (F.adm m hm) V
  simp only [Flow.S, Flow.Sbar, Flow.Em, Flow.Ebar]
  rw [← h]
  unfold fac
  have hf : (Finset.univ.filter (F.Retained m) : Finset (Finset (Link (Torus (F.side m))))) =
      Finset.univ.filter (Ret (F.side m) (F.βs m)) := by
    ext X
    simp [Flow.Retained, Ret]
  simp only [hf]
  ring

end YMFlow.Lib.OneStep

namespace YMFlow.Lib.OneStep

open NormedSpace
open scoped Matrix.Norms.Frobenius
open YMFlow
variable {N : ℕ}

/-- `u` is twice differentiable, with first derivative `u1` and second derivative `u2`. -/
def Tw (u u1 u2 : ℝ → YMFlow.Lib.SUChart.Mat N) : Prop := ∀ t, HasDerivAt u (u1 t) t ∧ HasDerivAt u1 (u2 t) t

end YMFlow.Lib.OneStep

namespace YMFlow.Lib.OneStep.Tw

open NormedSpace
open scoped Matrix.Norms.Frobenius
open YMFlow
variable {N : ℕ}

theorem mul {A A1 A2 B B1 B2 : ℝ → YMFlow.Lib.SUChart.Mat N} (hA : Tw A A1 A2) (hB : Tw B B1 B2) :
    Tw (fun t => A t * B t) (fun t => A1 t * B t + A t * B1 t)
      (fun t => A2 t * B t + A1 t * B1 t + (A1 t * B1 t + A t * B2 t)) := fun t =>
  ⟨(hA t).1.mul (hB t).1, ((hA t).2.mul (hB t).1).add ((hA t).1.mul (hB t).2)⟩

end YMFlow.Lib.OneStep.Tw

namespace YMFlow.Lib.OneStep

open NormedSpace
open scoped Matrix.Norms.Frobenius
open YMFlow
variable {N : ℕ}

theorem tw_exp (a : YMFlow.Lib.SUChart.Mat N) :
    Tw (fun t : ℝ => exp (t • a)) (fun t => exp (t • a) * a) (fun t => exp (t • a) * a * a) :=
  fun t => ⟨hasDerivAt_exp_smul_const a t, (hasDerivAt_exp_smul_const a t).mul_const a⟩

theorem tw_four (a b c d : YMFlow.Lib.SUChart.Mat N) :
    ∃ u1 u2 : ℝ → YMFlow.Lib.SUChart.Mat N,
      Tw (fun t : ℝ => exp (t • a) * exp (t • b) * exp (t • c) * exp (t • d)) u1 u2 ∧
        u1 0 = a + b + c + d ∧ (u2 0).trace = ((a + b + c + d) * (a + b + c + d)).trace := by
  refine ⟨_, _, ((((tw_exp a).mul (tw_exp b)).mul (tw_exp c)).mul (tw_exp d)), ?_, ?_⟩
  · simp
  · simp only [zero_smul, NormedSpace.exp_zero, one_mul, mul_one, add_mul, mul_add,
      Matrix.trace_add]
    rw [Matrix.trace_mul_comm b a, Matrix.trace_mul_comm c a, Matrix.trace_mul_comm d a,
      Matrix.trace_mul_comm c b, Matrix.trace_mul_comm d b, Matrix.trace_mul_comm d c]
    ring

/-- The flat matrices. -/
def m1 (N : ℕ) : Fin 4 → YMFlow.Lib.SUChart.Mat N := fun _ => 1

end YMFlow.Lib.OneStep

namespace YMFlow.Lib.OneStep

open YMFlow
open scoped ENNReal NNReal
variable {N : ℕ}

/-- The twist of the link `e` under the pull by `σ`: the identity if `σ` keeps the orientation, and
`X ↦ -Ad(U_{σe}⁻¹) X` otherwise. -/
def twLIE (σ : PointSym) (U : Field ℤ (SU N)) (e : Link ℤ) : Lie N ≃ₗᵢ[ℝ] Lie N :=
  if YMFlow.Lib.LatticeSym.sg σ e = 1 then LinearIsometryEquiv.refl ℝ _
  else (YMFlow.Lib.SUChart.adLIE (U (YMFlow.Lib.LatticeSym.linkMap σ e))⁻¹).trans (LinearIsometryEquiv.neg ℝ)

theorem twLIE_apply (σ : PointSym) (U : Field ℤ (SU N)) (e : Link ℤ) (X : Lie N) :
    twLIE σ U e X = if YMFlow.Lib.LatticeSym.sg σ e = 1 then X else -(adSU (U (YMFlow.Lib.LatticeSym.linkMap σ e))⁻¹ X) := by
  unfold twLIE
  split_ifs <;> rfl

theorem pull_expMul (σ : PointSym) (B : Field ℤ (Lie N)) (U : Field ℤ (SU N)) :
    (σ.toSym : Sym ℤ).pull (expMul B U) =
      expMul (fun e => twLIE σ U e (B (YMFlow.Lib.LatticeSym.linkMap σ e))) ((σ.toSym : Sym ℤ).pull U) := by
  funext e
  simp only [YMFlow.Lib.LatticeSym.pull_eq, expMul, twLIE_apply]
  by_cases h : YMFlow.Lib.LatticeSym.sg σ e = 1
  · simp [h]
  · simp only [h, if_false, mul_inv_rev, ← YMFlow.Lib.SUChart.expSU_neg]
    rw [YMFlow.Lib.SUChart.mul_expSU, YMFlow.Lib.SUChart.adSU_neg]

/-- The sign `s_e` as an element of the group of signs. -/
theorem twLIE_one (σ : PointSym) (e : Link ℤ) (X : Lie N) :
    twLIE σ (1 : Field ℤ (SU N)) e X = YMFlow.Lib.LatticeSym.sg σ e • X := by
  rw [twLIE_apply]
  rcases YMFlow.Lib.LatticeSym.sg_eq σ e with h | h
  · simp [h]
  · have hne : (-1 : ℝ) ≠ 1 := by norm_num
    simp [h, hne, YMFlow.Lib.SUChart.adSU_one]

/-- The linear isometry through which the chart of `f ∘ pull σ` at `U` is that of `f` at `U^σ`. -/
def pullL (σ : PointSym) (X : Finset (Link ℤ)) (U : Field ℤ (SU N)) :
    (σ.imageSet X → Lie N) ≃ₗᵢ[ℝ] (X → Lie N) :=
  YMFlow.Lib.SUChart.reindexLIE (imgEquiv σ X) fun e => twLIE σ U e.1

theorem chart_pull (σ : PointSym) {f : Field ℤ (SU N) → ℝ} {X : Finset (Link ℤ)}
    (hf : DependsOn f (X : Set (Link ℤ))) (U : Field ℤ (SU N)) :
    chart (fun V => f ((σ.toSym : Sym ℤ).pull V)) (σ.imageSet X) U =
      chart f X ((σ.toSym : Sym ℤ).pull U) ∘ pullL σ X U := by
  funext a
  unfold chart
  simp only [Function.comp_apply]
  apply hf
  intro e he
  have he' : e ∈ X := he
  rw [pull_expMul]
  simp only [expMul, extendZero, he', dif_pos, pullL, YMFlow.Lib.SUChart.reindexLIE_apply]
  have hm : YMFlow.Lib.LatticeSym.linkMap σ e ∈ σ.imageSet X := Finset.mem_image_of_mem _ he'
  rw [dif_pos hm]
  rfl

theorem derivX_pull_norm (σ : PointSym) {f : Field ℤ (SU N) → ℝ} {X : Finset (Link ℤ)}
    (hf : DependsOn f (X : Set (Link ℤ))) (U : Field ℤ (SU N)) (i : ℕ) :
    ‖derivX (fun V => f ((σ.toSym : Sym ℤ).pull V)) (σ.imageSet X) U i‖ =
      ‖derivX f X ((σ.toSym : Sym ℤ).pull U) i‖ := by
  unfold derivX
  rw [chart_pull σ hf U, LinearIsometryEquiv.norm_iteratedFDeriv_comp_right]
  simp

theorem supDeriv_pull_le (σ : PointSym) {f : Field ℤ (SU N) → ℝ} {X : Finset (Link ℤ)}
    (hf : DependsOn f (X : Set (Link ℤ))) (i : ℕ) :
    supDeriv (fun V => f ((σ.toSym : Sym ℤ).pull V)) (σ.imageSet X) i ≤ supDeriv f X i := by
  unfold supDeriv
  refine iSup_le fun U => ?_
  have h := derivX_pull_norm σ hf U i
  have h2 : (‖derivX (fun V => f ((σ.toSym : Sym ℤ).pull V)) (σ.imageSet X) U i‖₊ : ℝ≥0∞) =
      ‖derivX f X ((σ.toSym : Sym ℤ).pull U) i‖₊ := by
    congr 1
    exact NNReal.eq h
  rw [h2]
  exact le_iSup (fun U => (‖derivX f X U i‖₊ : ℝ≥0∞)) _

theorem isCk_pull (σ : PointSym) {f : Field ℤ (SU N) → ℝ} {X : Finset (Link ℤ)} {k : WithTop ℕ∞}
    (hf : DependsOn f (X : Set (Link ℤ))) (hk : IsCk k f X) :
    IsCk k (fun V => f ((σ.toSym : Sym ℤ).pull V)) (σ.imageSet X) := by
  intro U
  rw [chart_pull σ hf U]
  have h := hk ((σ.toSym : Sym ℤ).pull U)
  have h0 : (pullL σ X U) (0 : σ.imageSet X → Lie N) = 0 := map_zero _
  refine ContDiffAt.comp (0 : σ.imageSet X → Lie N) (g := chart f X ((σ.toSym : Sym ℤ).pull U)) ?_ ?_
  · rw [h0]; exact h
  · exact (pullL σ X U).toContinuousLinearEquiv.contDiff.contDiffAt

theorem pullL_single (σ : PointSym) (X : Finset (Link ℤ)) (f : Link ℤ) (hf : f ∈ X)
    (hf' : YMFlow.Lib.LatticeSym.linkMap σ f ∈ σ.imageSet X) (Z : Lie N) :
    pullL σ X (1 : Field ℤ (SU N)) (Pi.single ⟨YMFlow.Lib.LatticeSym.linkMap σ f, hf'⟩ Z) = Pi.single ⟨f, hf⟩ (YMFlow.Lib.LatticeSym.sg σ f • Z) := by
  funext e
  rw [pullL, YMFlow.Lib.SUChart.reindexLIE_apply, twLIE_one]
  by_cases h : e = ⟨f, hf⟩
  · subst h
    have h3 : imgEquiv σ X ⟨f, hf⟩ = ⟨YMFlow.Lib.LatticeSym.linkMap σ f, hf'⟩ := Subtype.ext rfl
    simp [h3]
  · have h' : imgEquiv σ X e ≠ ⟨YMFlow.Lib.LatticeSym.linkMap σ f, hf'⟩ := by
      intro h2
      apply h
      exact (imgEquiv σ X).injective (h2.trans (by
        apply Subtype.ext; rfl))
    simp [h, h']

end YMFlow.Lib.OneStep

namespace YMFlow.Lib.OneStep

open YMFlow
open scoped ENNReal NNReal
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}
variable (W : LocalTerms N c Cj)

theorem pulled_ck (σ : PointSym) (Y : Finset (Link ℤ)) :
    IsCk ((⊤ : ℕ∞) : WithTop ℕ∞) (fun V => W.a (Xs σ Y) ((σ.toSym : Sym ℤ).pull V)) Y := by
  have := isCk_pull σ (W.dep (Xs σ Y)) (W.smooth (Xs σ Y))
  rwa [imageSet_Xs] at this

theorem pulled_supDeriv_le (σ : PointSym) (Y : Finset (Link ℤ)) (i : ℕ) :
    supDeriv (fun V => W.a (Xs σ Y) ((σ.toSym : Sym ℤ).pull V)) Y i ≤
      supDeriv (W.a (Xs σ Y)) (Xs σ Y) i := by
  have := supDeriv_pull_le σ (W.dep (Xs σ Y)) i
  rwa [imageSet_Xs] at this

theorem normalize_smooth (Y : Finset (Link ℤ)) :
    IsCk ((⊤ : ℕ∞) : WithTop ℕ∞) (normalizeFamily W.a Y) Y := by
  intro U
  show ContDiffAt ℝ _ (fun x => (Fintype.card PointSym : ℝ)⁻¹ * ∑ σ,
    (chart (fun V => W.a (Xs σ Y) ((σ.toSym : Sym ℤ).pull V)) Y U x - W.a (Xs σ Y) 1)) 0
  exact contDiffAt_const.mul (ContDiffAt.sum fun σ _ => (pulled_ck W σ Y U).sub contDiffAt_const)

end YMFlow.Lib.OneStep

namespace YMFlow.Lib.OneStep

open NormedSpace
open scoped Matrix.Norms.Frobenius
open YMFlow
variable {N : ℕ}

/-- The real part of the trace, as a continuous linear form. -/
def trRe (N : ℕ) : YMFlow.Lib.SUChart.Mat N →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    (Complex.reLm ∘ₗ (Matrix.traceLinearMap (Fin N) ℝ ℂ))

theorem trRe_apply (M : YMFlow.Lib.SUChart.Mat N) : trRe N M = M.trace.re := rfl

/-- The ambient function whose restriction gives the chart of a plaquette term: the arguments are
the four Lie algebra elements and the matrices `U_0, U_1, U_2⁻¹, U_3⁻¹`. -/
def Psi (N : ℕ) (z : (Fin 4 → Lie N) × (Fin 4 → YMFlow.Lib.SUChart.Mat N)) : ℝ :=
  1 - trRe N (exp (YMFlow.Lib.SUChart.iota N (z.1 0)) * z.2 0 * exp (YMFlow.Lib.SUChart.iota N (z.1 1)) * z.2 1 * z.2 2 *
    exp (-(YMFlow.Lib.SUChart.iota N (z.1 2))) * z.2 3 * exp (-(YMFlow.Lib.SUChart.iota N (z.1 3)))) / N

/-- The matrices `U_0, U_1, U_2⁻¹, U_3⁻¹` of the links of a plaquette. -/
def mU (p : Plaq ℤ) (U : Field ℤ (SU N)) : Fin 4 → YMFlow.Lib.SUChart.Mat N :=
  ![(U (p.links 0) : YMFlow.Lib.SUChart.Mat N), (U (p.links 1) : YMFlow.Lib.SUChart.Mat N), star (U (p.links 2) : YMFlow.Lib.SUChart.Mat N),
    star (U (p.links 3) : YMFlow.Lib.SUChart.Mat N)]

/-- `mU` as a continuous function of the four link values. -/
def mm (N : ℕ) (V : Fin 4 → SU N) : Fin 4 → YMFlow.Lib.SUChart.Mat N :=
  ![(V 0 : YMFlow.Lib.SUChart.Mat N), (V 1 : YMFlow.Lib.SUChart.Mat N), ((V 2)⁻¹ : SU N), ((V 3)⁻¹ : SU N)]

theorem continuous_mm : Continuous (mm N) := by
  refine continuous_pi fun k => ?_
  fin_cases k <;> simp only [mm, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  · exact continuous_subtype_val.comp (continuous_apply 0)
  · exact continuous_subtype_val.comp (continuous_apply 1)
  · exact continuous_subtype_val.comp ((continuous_apply 2).inv)
  · exact continuous_subtype_val.comp ((continuous_apply 3).inv)

theorem mU_eq (p : Plaq ℤ) (U : Field ℤ (SU N)) : mU p U = mm N (fun k => U (p.links k)) := by
  funext k
  fin_cases k <;> simp [mU, mm, YMFlow.Lib.SUChart.coe_inv_SU]

theorem Psi_line (h : Fin 4 → Lie N) (t : ℝ) :
    Psi N (t • h, m1 N) = 1 - trRe N (exp (t • YMFlow.Lib.SUChart.iota N (h 0)) * exp (t • YMFlow.Lib.SUChart.iota N (h 1)) *
      exp (t • (-(YMFlow.Lib.SUChart.iota N (h 2)))) * exp (t • (-(YMFlow.Lib.SUChart.iota N (h 3))))) / N := by
  simp [Psi, m1, map_smul, smul_neg]

/-- The chart function at the flat field. -/
def GG (N : ℕ) (d : Fin 4 → Lie N) : ℝ := Psi N (d, m1 N)

theorem mU_one (p : Plaq ℤ) : mU p (1 : Field ℤ (SU N)) = m1 N := by
  funext k
  fin_cases k <;> simp [mU, m1]

theorem iteratedDeriv_Psi_line (h : Fin 4 → Lie N) :
    iteratedDeriv 2 (fun t : ℝ => Psi N (t • h, m1 N)) 0 = inner ℝ (Sv h) (Sv h) := by
  obtain ⟨u1, u2, hu, h1, h2⟩ := tw_four (YMFlow.Lib.SUChart.iota N (h 0)) (YMFlow.Lib.SUChart.iota N (h 1)) (-(YMFlow.Lib.SUChart.iota N (h 2)))
    (-(YMFlow.Lib.SUChart.iota N (h 3)))
  have hg : ∀ t, HasDerivAt (fun t : ℝ => Psi N (t • h, m1 N)) (0 - trRe N (u1 t) / N) t := by
    intro t
    simp only [Psi_line]
    exact (hasDerivAt_const t (1 : ℝ)).sub
      (((trRe N).hasFDerivAt.comp_hasDerivAt t (hu t).1).div_const _)
  have hg' : deriv (fun t : ℝ => Psi N (t • h, m1 N)) = fun t => 0 - trRe N (u1 t) / N :=
    funext fun t => (hg t).deriv
  have hg2 : HasDerivAt (fun t => 0 - trRe N (u1 t) / N) (0 - trRe N (u2 0) / N) 0 :=
    (hasDerivAt_const 0 (0 : ℝ)).sub
      (((trRe N).hasFDerivAt.comp_hasDerivAt 0 (hu 0).2).div_const _)
  rw [iteratedDeriv_succ, iteratedDeriv_one, hg', hg2.deriv, trRe_apply, h2]
  show _ = lieInner _ _
  unfold lieInner Sv
  simp only [YMFlow.Lib.SUChart.lie_mat_add, YMFlow.Lib.SUChart.lie_mat_neg, YMFlow.Lib.SUChart.iota_apply]
  ring

end YMFlow.Lib.OneStep

namespace YMFlow.Lib.OneStep

open scoped ENNReal NNReal
open YMFlow
variable {N : ℕ}

theorem norm_derivX_zero_Tail {R : Type} [CommRing R] [DecidableEq R] (f : Field R (SU N) → ℝ)
    (X : Finset (Link R)) (U : Field R (SU N)) : ‖derivX f X U 0‖ = |f U| := by
  rw [derivX, norm_iteratedFDeriv_zero, Real.norm_eq_abs]
  congr 1
  simp only [chart]
  congr 1
  funext e
  simp [expMul, extendZero, YMFlow.Lib.SUChart.expSU_zero']

theorem abs_le_supDeriv_zero {R : Type} [CommRing R] [DecidableEq R] (f : Field R (SU N) → ℝ)
    (X : Finset (Link R)) (U : Field R (SU N)) : ENNReal.ofReal |f U| ≤ supDeriv f X 0 := by
  have h1 : (‖derivX f X U 0‖₊ : ℝ≥0∞) ≤ supDeriv f X 0 :=
    le_iSup (fun U => (‖derivX f X U 0‖₊ : ℝ≥0∞)) U
  rw [← YMFlow.Lib.OneStep.norm_derivX_zero_Tail f X U]
  have : ENNReal.ofReal ‖derivX f X U 0‖ = (‖derivX f X U 0‖₊ : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_coe_nnreal, coe_nnnorm]
  rw [this]
  exact h1

end YMFlow.Lib.OneStep

namespace YMFlow.Lib.OneStep

open YMFlow
open scoped ENNReal NNReal
variable {N : ℕ}

theorem chart_zero' (f : Field ℤ (SU N) → ℝ) (X : Finset (Link ℤ)) (V : Field ℤ (SU N)) :
    chart f X V 0 = f V := by
  have h1 : extendZero X (0 : X → Lie N) = 0 := by
    funext e
    simp [extendZero]
  have h2 : expMul (0 : Field ℤ (Lie N)) V = V := by
    funext e
    simp [expMul, YMFlow.Lib.SUChart.expSU_zero']
  simp only [chart, h1, h2]

theorem norm_derivX_zero (f : Field ℤ (SU N) → ℝ) (X : Finset (Link ℤ)) (V : Field ℤ (SU N)) :
    ‖derivX f X V 0‖ = |f V| := by
  rw [derivX, norm_iteratedFDeriv_zero, chart_zero', Real.norm_eq_abs]

/-- Centering does not change the derivatives of positive order, and at most doubles the norms. -/
theorem derivX_center_le {f : Field ℤ (SU N) → ℝ} {X : Finset (Link ℤ)}
    (hs : IsCk ((⊤ : ℕ∞) : WithTop ℕ∞) f X) (U : Field ℤ (SU N)) (i : ℕ) :
    (‖derivX (fun V => f V - f 1) X U i‖₊ : ℝ≥0∞) ≤ 2 * supDeriv f X i := by
  by_cases hi : i = 0
  · subst hi
    have h1 : ‖derivX (fun V => f V - f 1) X U 0‖₊ ≤ ‖derivX f X U 0‖₊ + ‖derivX f X 1 0‖₊ := by
      rw [← NNReal.coe_le_coe]
      simp only [coe_nnnorm, NNReal.coe_add, norm_derivX_zero]
      exact abs_sub _ _
    calc (‖derivX (fun V => f V - f 1) X U 0‖₊ : ℝ≥0∞)
        ≤ ((‖derivX f X U 0‖₊ + ‖derivX f X 1 0‖₊ : ℝ≥0) : ℝ≥0∞) := by exact_mod_cast h1
      _ = (‖derivX f X U 0‖₊ : ℝ≥0∞) + ‖derivX f X 1 0‖₊ := by push_cast; rfl
      _ ≤ supDeriv f X 0 + supDeriv f X 0 := add_le_add (le_supDeriv _ _ _ _) (le_supDeriv _ _ _ _)
      _ = 2 * supDeriv f X 0 := by rw [two_mul]
  · have hc : chart (fun V => f V - f 1) X U = chart f X U - fun _ => f 1 := by
      funext a
      rfl
    have hd : derivX (fun V => f V - f 1) X U i = derivX f X U i := by
      unfold derivX
      rw [hc, iteratedFDeriv_sub_apply (contDiffAt_nat_of_isCk hs U i) contDiffAt_const,
        iteratedFDeriv_const_of_ne hi]
      simp
    rw [hd]
    calc (‖derivX f X U i‖₊ : ℝ≥0∞) ≤ supDeriv f X i := le_supDeriv _ _ _ _
      _ ≤ 2 * supDeriv f X i := by
        calc supDeriv f X i = 1 * supDeriv f X i := (one_mul _).symm
          _ ≤ 2 * supDeriv f X i := by gcongr; norm_num

end YMFlow.Lib.OneStep

namespace YMFlow.Lib.OneStep

open YMFlow
open scoped ENNReal NNReal
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}
variable (W : LocalTerms N c Cj)

theorem cNorm_normalize_le (Y : Finset (Link ℤ)) (j : ℕ) :
    cNorm (normalizeFamily W.a Y) Y j ≤
      (‖((Fintype.card PointSym : ℝ))⁻¹‖₊ : ℝ≥0∞) *
        ∑ σ, 2 * cNorm (W.a (Xs σ Y)) (Xs σ Y) j := by
  apply cNorm_le_of_forall
  intro U i hi
  have hg : ∀ σ ∈ (Finset.univ : Finset PointSym), ContDiffAt ℝ i
      (chart (fun V => W.a (Xs σ Y) ((σ.toSym : Sym ℤ).pull V) - W.a (Xs σ Y) 1) Y U) 0 := by
    intro σ _
    have h1 := contDiffAt_nat_of_isCk (pulled_ck W σ Y) U i
    exact h1.sub contDiffAt_const
  have h := derivX_avg_le Finset.univ
    (fun σ V => W.a (Xs σ Y) ((σ.toSym : Sym ℤ).pull V) - W.a (Xs σ Y) 1)
    ((Fintype.card PointSym : ℝ))⁻¹ Y U i hg
  refine h.trans ?_
  gcongr with σ _
  rw [normalize_term_eq W σ Y]
  refine (derivX_center_le (pulled_ck W σ Y) U i).trans ?_
  gcongr
  exact (pulled_supDeriv_le W σ Y i).trans
    ((le_iSup₂ (f := fun i (_ : i ∈ Finset.range (j + 1)) => supDeriv (W.a (Xs σ Y)) (Xs σ Y) i) i
      (Finset.mem_range.2 (by omega))))

theorem normalize_summable (j : ℕ) :
    ∑' Y : Finset (Link ℤ), ENNReal.ofReal (Real.exp (c * dOrigin Y)) *
      cNorm (normalizeFamily W.a Y) Y j ≤ ENNReal.ofReal (2 * Real.exp c * Cj j) := by
  calc ∑' Y : Finset (Link ℤ), ENNReal.ofReal (Real.exp (c * dOrigin Y)) *
        cNorm (normalizeFamily W.a Y) Y j
      ≤ ∑' Y : Finset (Link ℤ), ENNReal.ofReal (Real.exp (c * dOrigin Y)) *
          ((‖((Fintype.card PointSym : ℝ))⁻¹‖₊ : ℝ≥0∞) *
            ∑ σ, 2 * cNorm (W.a (Xs σ Y)) (Xs σ Y) j) :=
        ENNReal.tsum_le_tsum fun Y => by gcongr; exact cNorm_normalize_le W Y j
    _ = (‖((Fintype.card PointSym : ℝ))⁻¹‖₊ : ℝ≥0∞) * (2 * ∑ σ,
          ∑' Y : Finset (Link ℤ), ENNReal.ofReal (Real.exp (c * dOrigin Y)) *
            cNorm (W.a (Xs σ Y)) (Xs σ Y) j) := by
        have : ∀ Y : Finset (Link ℤ), ENNReal.ofReal (Real.exp (c * dOrigin Y)) *
            ((‖((Fintype.card PointSym : ℝ))⁻¹‖₊ : ℝ≥0∞) *
              ∑ σ, 2 * cNorm (W.a (Xs σ Y)) (Xs σ Y) j) =
            (‖((Fintype.card PointSym : ℝ))⁻¹‖₊ : ℝ≥0∞) * (2 * ∑ σ,
              ENNReal.ofReal (Real.exp (c * dOrigin Y)) * cNorm (W.a (Xs σ Y)) (Xs σ Y) j) := by
          intro Y
          rw [← Finset.mul_sum, ← Finset.mul_sum]
          ring
        simp_rw [this]
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
        congr 2
        exact Summable.tsum_finsetSum fun σ _ => ENNReal.summable
    _ ≤ (‖((Fintype.card PointSym : ℝ))⁻¹‖₊ : ℝ≥0∞) * (2 * ∑ _σ : PointSym,
          (ENNReal.ofReal (Real.exp c) * ENNReal.ofReal (Cj j))) := by
        gcongr with σ _
        exact tsum_sigma_le W σ j
    _ = ENNReal.ofReal (2 * Real.exp c * Cj j) := by
        rw [ofReal_card_inv, Finset.sum_const, Finset.card_univ, card_pointSym, nsmul_eq_mul]
        have h384 : ENNReal.ofReal 384⁻¹ * ((384 : ℕ) : ℝ≥0∞) = 1 := by
          rw [ENNReal.ofReal_inv_of_pos (by norm_num), ← ENNReal.ofReal_natCast]
          exact ENNReal.inv_mul_cancel (by simp) (by simp)
        rw [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2 * Real.exp c),
          ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
        calc ENNReal.ofReal 384⁻¹ * (2 * (((384 : ℕ) : ℝ≥0∞) *
              (ENNReal.ofReal (Real.exp c) * ENNReal.ofReal (Cj j))))
            = (ENNReal.ofReal 384⁻¹ * ((384 : ℕ) : ℝ≥0∞)) *
              (2 * (ENNReal.ofReal (Real.exp c) * ENNReal.ofReal (Cj j))) := by ring
          _ = _ := by rw [h384, one_mul]; simp [mul_assoc]

end YMFlow.Lib.OneStep

namespace YMFlow.Lib.OneStep

open YMFlow
open scoped ENNReal NNReal
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

/-- The normalized family `a'_Y` of a family of local terms is a family of local terms with the constants
`2 e^c C_j` (note, proof of Statement 2.16, averaging). -/
def normLT (W : LocalTerms N c Cj) : LocalTerms N c (fun j => 2 * Real.exp c * Cj j) where
  c_pos := W.c_pos
  a := normalizeFamily W.a
  dep := normalize_dep W
  smooth := normalize_smooth W
  gauge := normalize_gauge W
  summable := normalize_summable W

theorem normLT_a (W : LocalTerms N c Cj) : (normLT W).a = normalizeFamily W.a := rfl

end YMFlow.Lib.OneStep

namespace YMFlow.Lib.OneStep

open scoped ENNReal NNReal
open YMFlow

/-- The weighted row sums of a kernel with `‖K‖_ν ≤ C`. -/
theorem wrow {K : Kern} {ν C : ℝ} (hC : 0 ≤ C) (hK : K.wnorm ν ≤ ENNReal.ofReal C) (e : Link ℤ) :
    Summable (fun e' => Real.exp (ν * ldist e e') * |K e e'|) ∧
      ∑' e', Real.exp (ν * ldist e e') * |K e e'| ≤ C := by
  refine YMFlow.Lib.Series.real_of_ennreal_tsum (fun _ => mul_nonneg (Real.exp_pos _).le (abs_nonneg _)) hC ?_
  refine le_trans ?_ hK
  unfold Kern.wnorm
  refine le_trans ?_ (le_iSup _ e)
  refine le_trans ?_ (le_max_left _ _)
  exact le_of_eq (tsum_congr fun e' => (YMFlow.Lib.Misc.ofReal_exp_mul_nnnorm _ _).symm)

end YMFlow.Lib.OneStep

namespace YMFlow.Lib.OneStep

open YMFlow

theorem wrow_of_wnorm {K : Kern} {ν C : ℝ} (hC : 0 ≤ C) (hK : K.wnorm ν ≤ ENNReal.ofReal C) :
    WRow K ν C := fun e => wrow hC hK e

end YMFlow.Lib.OneStep

namespace YMFlow.Lib.OneStep

variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

theorem map_sum_two {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => E) ℝ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u v : ι → E) : T ![∑ i, u i, ∑ j, v j] = ∑ i, ∑ j, T ![u i, v j] := by
  have h := T.map_sum (fun k : Fin 2 => (![u, v] : Fin 2 → ι → E) k)
  have e1 : (fun k : Fin 2 => ∑ j, (![u, v] : Fin 2 → ι → E) k j) = ![∑ i, u i, ∑ j, v j] := by
    funext k; fin_cases k <;> rfl
  rw [e1] at h
  rw [h, ← YMFlow.Lib.Series.sum_pair_fun]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  congr 1
  funext k; fin_cases k <;> rfl

end YMFlow.Lib.OneStep

namespace YMFlow.Lib.OneStep

open scoped ENNReal
open YMFlow
variable {N : ℕ}

theorem supDeriv_comp_le {R S : Type} [CommRing R] [DecidableEq R] [CommRing S] [DecidableEq S]
    (g : Field S (SU N) → ℝ) (Y : Finset (Link S)) (hY : DependsOn g (Y : Set (Link S)))
    (T : Finset (Link R)) (τ : Link S → Link R) (hτ : ∀ y ∈ Y, τ y ∈ T) {l : ℕ}
    (hg : ∀ V : Field S (SU N), ContDiffAt ℝ (l : WithTop ℕ∞) (chart g Y V) 0) :
    supDeriv (fun V : Field R (SU N) => g (fun y => V (τ y))) T l ≤ supDeriv g Y l := by
  refine iSup_le fun U => ?_
  have h1 := chart_comp g Y hY T τ hτ U
  have h0 : (pullMap Y T τ hτ : (↥T → Lie N) →L[ℝ] _) 0 = 0 := map_zero _
  have hc : ContDiffAt ℝ (l : WithTop ℕ∞) (chart g Y (fun y => U (τ y)))
      ((pullMap Y T τ hτ : (↥T → Lie N) →L[ℝ] _) 0) := by
    rw [h0]; exact hg _
  have h2 := YMFlow.Lib.Taylor.iteratedFDeriv_comp_clm_right_of_contDiffAt (pullMap Y T τ hτ : (↥T → Lie N) →L[ℝ] _)
    hc (x := 0) (i := l) le_rfl
  have h3 : derivX (fun V : Field R (SU N) => g (fun y => V (τ y))) T U l =
      (derivX g Y (fun y => U (τ y)) l).compContinuousLinearMap
        fun _ => (pullMap Y T τ hτ : (↥T → Lie N) →L[ℝ] _) := by
    unfold derivX
    rw [h1, h2, h0]
  have h4 := ContinuousMultilinearMap.norm_compContinuousLinearMap_le
    (derivX g Y (fun y => U (τ y)) l) fun _ => (pullMap Y T τ hτ : (↥T → Lie N) →L[ℝ] _)
  have h5 : ‖derivX (fun V : Field R (SU N) => g (fun y => V (τ y))) T U l‖ ≤
      ‖derivX g Y (fun y => U (τ y)) l‖ := by
    rw [h3]
    refine h4.trans ?_
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    calc _ ≤ ‖derivX g Y (fun y => U (τ y)) l‖ * 1 ^ l := by
          gcongr
          exact norm_pullMap_le Y T τ hτ
      _ = _ := by simp
  calc (‖derivX (fun V : Field R (SU N) => g (fun y => V (τ y))) T U l‖₊ : ℝ≥0∞)
      ≤ (‖derivX g Y (fun y => U (τ y)) l‖₊ : ℝ≥0∞) := by exact_mod_cast h5
    _ ≤ _ := le_iSup (fun V : Field S (SU N) => (‖derivX g Y V l‖₊ : ℝ≥0∞)) _

theorem supDeriv_torusTerm_le {L : ℕ+} (g : Field ℤ (SU N) → ℝ) (Y : Finset (Link ℤ))
    (hY : DependsOn g (Y : Set (Link ℤ))) (x : Pt (Torus L)) {l : ℕ}
    (hg : ∀ V : Field ℤ (SU N), ContDiffAt ℝ (l : WithTop ℕ∞) (chart g Y V) 0) :
    supDeriv (torusTerm g x) (torusImage x Y) l ≤ supDeriv g Y l := by
  rw [torusTerm_eq]
  exact supDeriv_comp_le g Y hY (torusImage x Y) (torusLinkMap L x) (fun _ hy => torusLinkMap_mem x hy) hg

end YMFlow.Lib.OneStep
