module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.SmoothSeries
public import YMFlow.M2.Statements.OneLoop
public import YMFlow.M3.Statements.Common
public import YMFlow.Lib.Laplace.Laplace03
public import YMFlow.Lib.Laplace.Laplace06
public import YMFlow.Lib.LatticeSym.LatticeSym04
public import YMFlow.Lib.Misc.Misc01
public import YMFlow.Lib.Misc.Misc05
public import YMFlow.Lib.Misc.Misc09
public import YMFlow.Lib.Misc.Misc14
public import YMFlow.Lib.Misc.Misc15
public import YMFlow.Lib.Misc.Misc26
public import YMFlow.Lib.Misc.Misc28
public import YMFlow.Lib.OneStep.OneStep03
public import YMFlow.Lib.OneStep.OneStep12
public import YMFlow.Lib.Resolvent.Resolvent07
public import YMFlow.Lib.SUChart.SUChart03
public import YMFlow.Lib.SUChart.SUChart04
public import YMFlow.Lib.SUChart.SUChart05
public import YMFlow.Lib.SUChart.SUChart07
public import YMFlow.Lib.Series.Series02
public import YMFlow.Lib.Taylor.Taylor09
public import YMFlow.Lib.Taylor.Taylor14
public import YMFlow.Lib.Taylor.Taylor17
public import YMFlow.Lib.Taylor.Taylor21
public import YMFlow.Lib.Taylor.Taylor22
public import YMFlow.Lib.Taylor.Taylor25
public import YMFlow.Lib.Taylor.Taylor27
public import YMFlow.Lib.Taylor.Taylor31
public import YMFlow.Lib.Taylor.Taylor33
public import YMFlow.Lib.Taylor.Taylor34
public import YMFlow.Lib.Taylor.Taylor40
public import YMFlow.Lib.Torus.Torus03
public import YMFlow.Lib.Torus.Torus06
public import YMFlow.Lib.Torus.Torus07
public import YMFlow.Lib.Torus.Torus09

/-!
# YMFlow.Lib.Laplace.Laplace05

Library subject `Laplace`: canonical copies of declarations that two or more proofs of M1, M2, M3 had copied,
moved here unchanged except for their names. Sources:

- `YMFlow.M3.Proofs.Spin.Ord1a`
- `YMFlow.M3.Proofs.Spin.TK`
- `YMFlow.M3.Proofs.Spin.Kappa`
- `YMFlow.M3.Proofs.Spin.KD`
- `YMFlow.M3.Proofs.Spin.KDterm`
- `YMFlow.M3.Proofs.Spin.Ord0`
- `YMFlow.M3.Proofs.Spin.Ord1c`
- `YMFlow.M3.Proofs.Spin.Frame`
- `YMFlow.M3.Proofs.Spin.Order1`
- `YMFlow.M3.Proofs.Spin.Sym`
- `YMFlow.M3.Proofs.Spin.Sym0`
- `YMFlow.M3.Proofs.Spin.Ord1b`
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Laplace

open YMFlow YMFlow.LocalTerms YMFlow.M3
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

theorem tcM_Ex0 (X : Lie N) (r : ℝ) : YMFlow.Lib.Taylor.tcM 0 (fun t => YMFlow.Lib.SUChart.Ex X (r * t)) = 1 := by
  rw [YMFlow.Lib.Taylor.tcM_Ex]; simp

theorem tcM_Ex1 (X : Lie N) (r : ℝ) : YMFlow.Lib.Taylor.tcM 1 (fun t => YMFlow.Lib.SUChart.Ex X (r * t)) = r • adMat X := by
  rw [YMFlow.Lib.Taylor.tcM_Ex]; simp

end YMFlow.Lib.Laplace

namespace YMFlow.Lib.Laplace

open Filter Topology
open YMFlow YMFlow.LocalTerms
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

/-- l.image (ii) for all `‖X‖ ≤ 1` (`X = ‖X‖X₁`, `U^{(t)}(X) = U^{(‖X‖t)}(X₁)`). -/
theorem image_all {ε : ℝ} {K : Construction N ε} (hI : M2.Image.Stmt N ε K) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ X : Lie N, ‖X‖ ≤ 1 → ∀ t : ℝ, |t| ≤ t₀ →
      ∀ (c : ℝ) (Cj : ℕ → ℝ) (W : LocalAction N c Cj) (e : Link ℤ) (Y : Lie N),
        HasDerivAt (fun s : ℝ => W.diff (magField X t) (expMul (s • atLink e Y) (magField X t))) 0 0 := by
  obtain ⟨t₀, ht₀, h⟩ := hI
  refine ⟨t₀, ht₀, fun X hX t ht c Cj W e Y => ?_⟩
  by_cases hX0 : X = 0
  · by_cases hY : Y = 0
    · subst hY
      have e1 : (fun s : ℝ => W.diff (magField X t) (expMul (s • atLink e (0 : Lie N)) (magField X t))) =
          fun _ => W.diff (magField X t) (magField X t) := by
        funext s
        rw [show atLink e (0 : Lie N) = 0 from Pi.single_zero e, smul_zero, YMFlow.Lib.Taylor.expMul_zero]
      rw [e1]
      exact hasDerivAt_const _ _
    · have hX₁ : ‖(‖Y‖⁻¹ : ℝ) • Y‖ = 1 := norm_smul_inv_norm hY
      have e1 : magField X t = magField ((‖Y‖⁻¹ : ℝ) • Y) 0 := by
        rw [hX0, show (0 : Lie N) = (0 : ℝ) • ((‖Y‖⁻¹ : ℝ) • Y) from (zero_smul _ _).symm, magField_smul,
          zero_mul]
      rw [e1]
      exact (h _ hX₁ 0 (by rw [abs_zero]; exact ht₀.le)).2 c Cj W e Y
  · have hX₁ : ‖(‖X‖⁻¹ : ℝ) • X‖ = 1 := norm_smul_inv_norm hX0
    have hn : (‖X‖ : ℝ) ≠ 0 := norm_ne_zero_iff.2 hX0
    have e1 : magField X t = magField ((‖X‖⁻¹ : ℝ) • X) (‖X‖ * t) := by
      rw [magField_smul, ← mul_assoc, inv_mul_cancel₀ hn, one_mul]
    have ht' : |‖X‖ * t| ≤ t₀ := by
      rw [abs_mul, abs_norm]
      calc ‖X‖ * |t| ≤ 1 * |t| := mul_le_mul_of_nonneg_right hX (abs_nonneg t)
        _ ≤ t₀ := by rw [one_mul]; exact ht
    rw [e1]
    exact (h _ hX₁ _ ht').2 c Cj W e Y

end YMFlow.Lib.Laplace

namespace YMFlow.Lib.Laplace

open YMFlow YMFlow.LocalTerms
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

/-- `Σ_p D²h_p(1)[X@e, Y@e']`. -/
def HS (W : LocalTerms N c Cj) (e e' : Link ℤ) (X Y : Lie N) : ℝ :=
  ∑' p, YMFlow.Lib.Taylor.hess2 (YMFlow.Lib.Series.fT W p) 1 (atLink e X) (atLink e' Y)

end YMFlow.Lib.Laplace

namespace YMFlow.Lib.Laplace

open Filter Topology
open YMFlow YMFlow.LocalTerms
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

theorem norm_rT_atLink_le (e : Link ℤ) (Y : Lie N) (T : Finset (Link ℤ)) :
    ‖YMFlow.Lib.Taylor.rT T (atLink e Y)‖ ≤ if e ∈ T then ‖Y‖ else 0 := by
  split_ifs with h
  · refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun f => ?_
    simp only [YMFlow.Lib.Taylor.rT, LinearMap.coe_mk, AddHom.coe_mk, atLink]
    by_cases hf : (f : Link ℤ) = e
    · rw [hf, Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne hf, norm_zero]; exact norm_nonneg _
  · have : YMFlow.Lib.Taylor.rT T (atLink e Y) = 0 := by
      funext f
      have hf : (f : Link ℤ) ≠ e := fun hf => h (hf ▸ f.2)
      simp [YMFlow.Lib.Taylor.rT, atLink, Pi.single_eq_of_ne hf]
    rw [this, norm_zero]

end YMFlow.Lib.Laplace

namespace YMFlow.Lib.Laplace

open YMFlow YMFlow.LocalTerms
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

theorem rT_atLink_mem {T : Finset (Link ℤ)} {e : Link ℤ} (he : e ∈ T) (X : Lie N) :
    YMFlow.Lib.Taylor.rT T (atLink e X) = Pi.single (⟨e, he⟩ : T) X := by
  funext f
  by_cases hf : (f : Link ℤ) = e
  · have : f = ⟨e, he⟩ := Subtype.ext hf
    subst this
    simp [YMFlow.Lib.Taylor.rT, atLink]
  · have : f ≠ ⟨e, he⟩ := fun h => hf (congrArg Subtype.val h)
    simp [YMFlow.Lib.Taylor.rT, atLink, Pi.single_eq_of_ne hf, Pi.single_eq_of_ne this]

end YMFlow.Lib.Laplace

namespace YMFlow.Lib.Laplace

open Filter Topology
open YMFlow
variable {N : ℕ}

/-- **`𝒦𝒟 = 0` for one term:** `D²h[w@e, 𝒟φ] + Dh[M@e] = 0`. -/
theorem term_KD {h : Field ℤ (SU N) → ℝ} {T : Finset (Link ℤ)} (hdep : DependsOn h (T : Set (Link ℤ)))
    (hsm : IsCk ((⊤ : ℕ∞) : WithTop ℕ∞) h T) (hg : GaugeInv h) (V : Field ℤ (SU N)) (φ : Pt ℤ → Lie N)
    (e : Link ℤ) (w : Lie N) :
    YMFlow.Lib.Taylor.hess2 h V (atLink e w) (fun f => adSU (V f) (φ f.tgt) - φ f.1) +
      fderiv ℝ (chart h T V) 0 (YMFlow.Lib.Taylor.rT T (atLink e (mixM (φ e.1) w (adSU (V e) (φ e.tgt))))) = 0 := by
  set a : Field ℤ (Lie N) := fun f => φ f.1 with ha
  set b : Field ℤ (Lie N) := fun f => adSU (V f) (φ f.tgt) with hb
  set Z := ZT T a (atLink e w) b with hZdef
  have hG : ContDiffAt ℝ 2 (chart h T V) (Z 0) := by
    rw [hZdef, ZT_zero]; exact (hsm V).of_le (YMFlow.Lib.Taylor.le_smooth 2)
  have hZ : ContDiffAt ℝ 2 Z 0 := (contDiffAt_ZT T a (atLink e w) b).of_le (YMFlow.Lib.Taylor.le_smooth 2)
  have key := fderiv_fderiv_comp hG hZ (1, 0) (0, 1)
  have hloc := chart_ZT hdep hg V φ e w
  have hzero : fderiv ℝ (fderiv ℝ (chart h T V ∘ Z)) 0 (1, 0) (0, 1) = 0 := by
    rw [hloc.fderiv.fderiv_eq]
    exact fderiv_fderiv_dir_zero (fderiv_dir_zero (fun x s => by simp)) 0 (1, 0)
  rw [hzero, hZdef, ZT_zero, fderiv_ZT, fderiv_ZT, fderiv_fderiv_ZT] at key
  have e1 : (fun f : T => fderiv ℝ (z3 (a f) (atLink e w f) (b f)) 0 (1, 0)) = YMFlow.Lib.Taylor.rT T (atLink e w) :=
    funext fun f => fderiv_z3_10 _ _ _
  have e2 : (fun f : T => fderiv ℝ (z3 (a f) (atLink e w f) (b f)) 0 (0, 1)) =
      YMFlow.Lib.Taylor.rT T (fun f => adSU (V f) (φ f.tgt) - φ f.1) :=
    funext fun f => fderiv_z3_01 _ _ _
  have e3 : (fun f : T => fderiv ℝ (fderiv ℝ (z3 (a f) (atLink e w f) (b f))) 0 (1, 0) (0, 1)) =
      YMFlow.Lib.Taylor.rT T (atLink e (mixM (φ e.1) w (adSU (V e) (φ e.tgt)))) := by
    funext f
    by_cases hf : (f : Link ℤ) = e
    · subst hf
      simp [YMFlow.Lib.Taylor.rT, atLink, mixM, ha, hb]
    · have h0 : atLink e w (f : Link ℤ) = 0 := by simp [atLink, hf]
      have h0' : atLink e (mixM (φ e.1) w (adSU (V e) (φ e.tgt))) (f : Link ℤ) = 0 := by simp [atLink, hf]
      simp only [YMFlow.Lib.Taylor.rT, LinearMap.coe_mk, AddHom.coe_mk, h0, h0']
      exact fderiv_fderiv_z3_zero _ _
  rw [e1, e2, e3] at key
  rw [YMFlow.Lib.Taylor.hess2_eq hdep hsm]
  exact key.symm

end YMFlow.Lib.Laplace

namespace YMFlow.Lib.Laplace

open Filter Topology
open YMFlow YMFlow.LocalTerms
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

theorem hess2_sum_right {h : Field ℤ (SU N) → ℝ} {T : Finset (Link ℤ)} (hdep : DependsOn h (T : Set (Link ℤ)))
    (hsm : IsCk ((⊤ : ℕ∞) : WithTop ℕ∞) h T) (V : Field ℤ (SU N)) (v : Field ℤ (Lie N)) (S : Finset (Link ℤ))
    (c : Link ℤ → Lie N) :
    YMFlow.Lib.Taylor.hess2 h V v (∑ e' ∈ S, atLink e' (c e')) = ∑ e' ∈ S, YMFlow.Lib.Taylor.hess2 h V v (atLink e' (c e')) := by
  simp only [YMFlow.Lib.Taylor.hess2_eq hdep hsm, map_sum]

end YMFlow.Lib.Laplace

namespace YMFlow.Lib.Laplace

open YMFlow YMFlow.LocalTerms
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

theorem derivX_two_single {h : Field ℤ (SU N) → ℝ} {T : Finset (Link ℤ)} (hdep : DependsOn h (T : Set (Link ℤ)))
    (hsm : IsCk ((⊤ : ℕ∞) : WithTop ℕ∞) h T) {e e' : Link ℤ} (he : e ∈ T) (he' : e' ∈ T) (X Y : Lie N) :
    derivX h T 1 2 ![Pi.single (⟨e, he⟩ : T) X, Pi.single (⟨e', he'⟩ : T) Y] =
      YMFlow.Lib.Taylor.hess2 h 1 (atLink e X) (atLink e' Y) := by
  rw [YMFlow.Lib.Taylor.hess2_eq hdep hsm, derivX, iteratedFDeriv_two_apply, rT_atLink_mem he, rT_atLink_mem he']
  rfl

theorem derivForm_two {h : Field ℤ (SU N) → ℝ} {T : Finset (Link ℤ)} (hdep : DependsOn h (T : Set (Link ℤ)))
    (hsm : IsCk ((⊤ : ℕ∞) : WithTop ℕ∞) h T) (e e' : Link ℤ) (X Y : Lie N) :
    derivForm h T 2 ![e, e'] ![X, Y] = YMFlow.Lib.Taylor.hess2 h 1 (atLink e X) (atLink e' Y) := by
  unfold derivForm
  by_cases hm : ∀ i, (![e, e'] : Fin 2 → Link ℤ) i ∈ T
  · have h0 : e ∈ T := hm 0
    have h1 : e' ∈ T := hm 1
    rw [dif_pos hm, ContinuousMultilinearMap.compContinuousLinearMap_apply,
      ← derivX_two_single hdep hsm h0 h1 X Y]
    congr 1
    funext i
    fin_cases i <;> rfl
  · rw [dif_neg hm]
    by_cases h1 : e ∈ T
    · have h2 : e' ∉ T := fun h2 => hm fun i => by fin_cases i; exacts [h1, h2]
      rw [YMFlow.Lib.Taylor.hess2_eq_zero_right hdep hsm _ h2]; rfl
    · rw [YMFlow.Lib.Taylor.hess2_eq_zero_left hdep hsm _ h1]; rfl

theorem magField_zero (X : Lie N) : magField X 0 = 1 := by
  funext f
  rw [YMFlow.Lib.Misc.magField_th1, zero_mul, zero_smul, YMFlow.Lib.SUChart.expSU_zero']
  rfl

theorem HH_zero (W : LocalTerms N c Cj) (X : Lie N) (e e' : Link ℤ) (γ δ : LieIdx N) :
    YMFlow.Lib.Taylor.HH W X e e' 0 γ δ = HS W e e' (lieBasis N γ) (lieBasis N δ) := by
  show ∑' p, YMFlow.Lib.Taylor.hess2 (YMFlow.Lib.Series.fT W p) (magField X 0) _ _ = _
  rw [magField_zero]
  rfl

end YMFlow.Lib.Laplace

namespace YMFlow.Lib.Laplace

open YMFlow YMFlow.LocalTerms YMFlow.M3
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

theorem theta_eO (i : Dir) : YMFlow.Lib.Taylor.theta (eO i) = 0 := by simp [YMFlow.Lib.Taylor.theta, YMFlow.Lib.Laplace.th1, eO]

end YMFlow.Lib.Laplace

namespace YMFlow.Lib.Laplace

open YMFlow YMFlow.LocalTerms YMFlow.M3
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}
variable {ε : ℝ} {K : Construction N ε} {q : ℕ}

theorem two_theta (f : Link ℤ) : 2 * YMFlow.Lib.Taylor.theta f = YMFlow.Lib.OneStep.wv 1 f * (f.1 0 : ℝ) := by
  unfold YMFlow.Lib.Taylor.theta YMFlow.Lib.Laplace.th1 YMFlow.Lib.OneStep.wv
  split_ifs <;> ring

end YMFlow.Lib.Laplace

namespace YMFlow.Lib.Laplace

open Filter Topology
open YMFlow YMFlow.LocalTerms
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

theorem transDA_basis (X : Lie N) (t : ℝ) (e' : Link ℤ) (x : Pt ℤ) (β : LieIdx N) :
    transDA X t 0 (Pi.single x (lieBasis N β)) e' = matAct (YMFlow.Lib.Taylor.Dm X t e' x) (lieBasis N β) :=
  YMFlow.Lib.SUChart.lie_ext_basis fun α => by rw [YMFlow.Lib.Taylor.Dm_entry, YMFlow.Lib.SUChart.inner_basis_matAct_basis]

theorem Dphi_eq_sum (V : Field ℤ (SU N)) (x : Pt ℤ) (Y : Lie N) :
    Dphi V (Pi.single x Y) = ∑ e' ∈ YMFlow.Lib.Misc.sL x, atLink e' (Dphi V (Pi.single x Y) e') := by
  funext f
  rw [Finset.sum_apply]
  simp only [atLink, Pi.single_apply]
  rw [Finset.sum_ite_eq]
  split_ifs with hf
  · rfl
  · have h1 : f.tgt ≠ x := fun h' => hf (YMFlow.Lib.Taylor.mem_Sx (Or.inr h'))
    have h2 : f.1 ≠ x := fun h' => hf (YMFlow.Lib.Taylor.mem_Sx (Or.inl h'))
    simp [Dphi, h1, h2, YMFlow.Lib.SUChart.adSU_zero]

end YMFlow.Lib.Laplace

namespace YMFlow.Lib.Laplace

open YMFlow YMFlow.LocalTerms YMFlow.M3
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

theorem mem_pair_iff {x : Pt ℤ} {f : Link ℤ} : x ∈ ({f.1, f.tgt} : Finset (Pt ℤ)) ↔ f ∈ YMFlow.Lib.Misc.sL x := by
  rw [YMFlow.Lib.Misc.mem_Sx_iff, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (h | h)
    · exact Or.inl h.symm
    · exact Or.inr h.symm
  · rintro (h | h)
    · exact Or.inl h.symm
    · exact Or.inr h.symm

end YMFlow.Lib.Laplace

namespace YMFlow.Lib.Laplace

open Filter Topology
open YMFlow YMFlow.LocalTerms
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

theorem Dphi_basis (X : Lie N) (t : ℝ) (e' : Link ℤ) (x : Pt ℤ) (β : LieIdx N) :
    Dphi (magField X t) (Pi.single x (lieBasis N β)) e' = matAct (YMFlow.Lib.Taylor.Th X t e' * YMFlow.Lib.Taylor.Dm X t e' x) (lieBasis N β) := by
  have h1 : transDA X t 0 (Pi.single x (lieBasis N β)) e' =
      matAct (YMFlow.Lib.SUChart.Ex X (-(YMFlow.Lib.Taylor.theta e' * t))) (Dphi (magField X t) (Pi.single x (lieBasis N β)) e') := by
    unfold transDA
    rw [YMFlow.Lib.Taylor.matAct_zero_field, YMFlow.Lib.Taylor.gaugeDerivD_zero, YMFlow.Lib.Taylor.Upsilon_m_x]
    rfl
  rw [transDA_basis] at h1
  rw [YMFlow.Lib.SUChart.matAct_mul, h1, ← YMFlow.Lib.SUChart.matAct_mul, YMFlow.Lib.Taylor.Th_eq, ← YMFlow.Lib.SUChart.Ex_add, add_neg_cancel, YMFlow.Lib.SUChart.Ex_zero, YMFlow.Lib.SUChart.matAct_one]

end YMFlow.Lib.Laplace

namespace YMFlow.Lib.Laplace

open YMFlow YMFlow.LocalTerms YMFlow.M3
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

theorem Th_eO (X : Lie N) (t : ℝ) (i : Dir) : YMFlow.Lib.Taylor.Th X t (eO i) = 1 := by
  rw [YMFlow.Lib.Taylor.Th_eq, theta_eO, zero_mul, YMFlow.Lib.SUChart.Ex_zero]

theorem Kt_eO (W : LocalTerms N c Cj) (X : Lie N) (i : Dir) (e' : Link ℤ) :
    (fun t => YMFlow.Lib.Taylor.Kt W X t (eO i) e') = fun t => YMFlow.Lib.Taylor.HH W X (eO i) e' t * YMFlow.Lib.SUChart.Ex X (YMFlow.Lib.Taylor.theta e' * t) := by
  funext t
  rw [YMFlow.Lib.Taylor.Kt, Th_eO, YMFlow.Lib.Taylor.Th_eq, Matrix.transpose_one, Matrix.one_mul]

/-- `𝒟𝒟*` at `t = 0`. -/
def DDs (e e' : Link ℤ) : ℝ := ∑ x ∈ ({e.1, e.tgt} : Finset (Pt ℤ)), YMFlow.Lib.Taylor.sg e x * YMFlow.Lib.Taylor.sg e' x

theorem tsum_sg (i' : Dir) (x : Pt ℤ) (G : Link ℤ → ℂ) :
    ∑' e', G e' * ((YMFlow.Lib.OneStep.wv i' e' * YMFlow.Lib.Taylor.sg e' x : ℝ) : ℂ) = G (x - unit i', i') - G (x, i') := by
  have hne : ((x - unit i', i') : Link ℤ) ≠ (x, i') := fun h => by
    have := congrArg Prod.fst h
    exact YMFlow.Lib.Misc.unit_ne_zero i' (by simpa using this)
  rw [tsum_eq_sum (s := {(x - unit i', i'), (x, i')}), Finset.sum_pair hne]
  · have h1 : YMFlow.Lib.Taylor.sg ((x - unit i', i') : Link ℤ) x = 1 := by
      have : x ≠ x - unit i' := fun h => YMFlow.Lib.Misc.unit_ne_zero i' (by
        have := congrArg (fun y => x - y) h; simpa using this.symm)
      simp [YMFlow.Lib.Taylor.sg, Link.tgt, this]
    have h2 : YMFlow.Lib.Taylor.sg ((x, i') : Link ℤ) x = -1 := by
      have : x ≠ x + unit i' := fun h => YMFlow.Lib.Misc.unit_ne_zero i' (by simpa using h.symm)
      simp [YMFlow.Lib.Taylor.sg, Link.tgt, this]
    rw [h1, h2]
    simp [YMFlow.Lib.OneStep.wv]
    ring
  · intro (e' : Link ℤ) he'
    by_cases hw : e'.2 = i'
    · have h3 : YMFlow.Lib.Taylor.sg e' x = 0 := by
        unfold YMFlow.Lib.Taylor.sg
        have ha : x ≠ e'.tgt := fun h => he' (by
          have : e' = (x - unit i', i') := Prod.ext (by
            show e'.1 = x - unit i'
            rw [h, Link.tgt, hw]; abel) hw
          simp [this])
        have hb : x ≠ e'.1 := fun h => he' (by
          have : e' = (x, i') := Prod.ext h.symm hw
          simp [this])
        rw [if_neg ha, if_neg hb, sub_self]
      simp [h3]
    · simp [YMFlow.Lib.OneStep.wv, hw]

end YMFlow.Lib.Laplace

namespace YMFlow.Lib.Laplace

open YMFlow YMFlow.LocalTerms YMFlow.M3
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ} {ε : ℝ} {K : Construction N ε} {q : ℕ}

/-- `Σ_{x ∈ ∂e₀} s(e₀,x)(G_x(x - u_j, j) - G_x(x, j))`. -/
def Sx2 (i j : Dir) (G : Pt ℤ → Link ℤ → ℝ) : ℝ :=
  ∑ x ∈ ({(eO i).1, (eO i).tgt} : Finset (Pt ℤ)), YMFlow.Lib.Taylor.sg (eO i) x * (G x (x - unit j, j) - G x (x, j))

end YMFlow.Lib.Laplace

namespace YMFlow.Lib.Laplace

open YMFlow YMFlow.LocalTerms YMFlow.M3
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}
variable {ε : ℝ} {K : Construction N ε} {q : ℕ}

theorem rx_fst (f : Link ℤ) : rx f f.1 = -YMFlow.Lib.Taylor.theta f := (YMFlow.Lib.Taylor.theta_src f).symm

end YMFlow.Lib.Laplace

namespace YMFlow.Lib.Laplace

open YMFlow YMFlow.LocalTerms YMFlow.M3
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

/-- `[t^j]Φ(e,e')_{αβ}`. -/
def cf (W : LocalTerms N c Cj) (X : Lie N) (j : ℕ) (e e' : Link ℤ) (α β : LieIdx N) : ℝ :=
  YMFlow.Lib.Taylor.tcM j (fun t => YMFlow.Lib.Taylor.Phi W X t e e') α β

/-- The coefficients of the Fourier series. -/
def cc (W : LocalTerms N c Cj) (X : Lie N) (i' : Dir) (j : ℕ) (e : Link ℤ) (α β : LieIdx N) (e' : Link ℤ) : ℂ :=
  ((YMFlow.Lib.OneStep.wv i' e' * cf W X j e e' α β : ℝ) : ℂ)

theorem dv_shift (e e'' : Link ℤ) : YMFlow.Lib.Misc.dv e (YMFlow.Lib.Misc.tl e.1 e'') = YMFlow.Lib.Misc.dv (eO e.2) e'' := by
  funext a
  have h := YMFlow.Lib.Taylor.midpt_shL e.1 (eO e.2) a
  rw [shL_eO] at h
  simp only [YMFlow.Lib.Misc.dv, Pi.sub_apply, YMFlow.Lib.Taylor.midpt_shL, h]
  ring

/-- The bound `Σ_{e'} YMFlow.Lib.Taylor.dom(e,e')(4(1+|d|))^M`, independent of `X`. -/
def Bd (W : LocalTerms N c Cj) (e : Link ℤ) (M : ℕ) : ℝ :=
  ∑' e', YMFlow.Lib.Taylor.dom W e e' * (1 + ‖YMFlow.Lib.Misc.dv e e'‖) ^ M * 4 ^ M

end YMFlow.Lib.Laplace

namespace YMFlow.Lib.Laplace

open YMFlow YMFlow.LocalTerms YMFlow.M3
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ} {ε : ℝ} {K : Construction N ε} {q : ℕ}

theorem hasSum_sg (i' : Dir) (x : Pt ℤ) (G : Link ℤ → ℝ) :
    HasSum (fun e' => YMFlow.Lib.OneStep.wv i' e' * YMFlow.Lib.Taylor.sg e' x * G e') (G (x - unit i', i') - G (x, i')) := by
  have hs : Summable fun e' => YMFlow.Lib.OneStep.wv i' e' * YMFlow.Lib.Taylor.sg e' x * G e' :=
    summable_of_ne_finset_zero (s := YMFlow.Lib.Misc.sL x) fun e' he' => by rw [YMFlow.Lib.Taylor.sg_eq_zero he']; ring
  refine hs.hasSum_iff.2 ?_
  have h := tsum_sg i' x fun e' => (G e' : ℂ)
  rw [show (fun e' => (G e' : ℂ) * ((YMFlow.Lib.OneStep.wv i' e' * YMFlow.Lib.Taylor.sg e' x : ℝ) : ℂ)) =
    fun e' => ((YMFlow.Lib.OneStep.wv i' e' * YMFlow.Lib.Taylor.sg e' x * G e' : ℝ) : ℂ) from funext fun _ => by push_cast; ring,
    ← Complex.ofReal_tsum] at h
  exact_mod_cast h

/-- **The finite `𝒟𝒟*` sums.** -/
theorem hasSum_Sx2 (i j : Dir) (G : Pt ℤ → Link ℤ → ℝ) :
    HasSum (fun e' => YMFlow.Lib.OneStep.wv j e' * ∑ x ∈ ({(eO i).1, (eO i).tgt} : Finset (Pt ℤ)), YMFlow.Lib.Taylor.sg (eO i) x * YMFlow.Lib.Taylor.sg e' x * G x e')
      (Sx2 i j G) := by
  have h := hasSum_sum (s := ({(eO i).1, (eO i).tgt} : Finset (Pt ℤ))) fun x _ =>
    (hasSum_sg j x (G x)).mul_left (YMFlow.Lib.Taylor.sg (eO i) x)
  have e1 : (fun e' => YMFlow.Lib.OneStep.wv j e' * ∑ x ∈ ({(eO i).1, (eO i).tgt} : Finset (Pt ℤ)),
      YMFlow.Lib.Taylor.sg (eO i) x * YMFlow.Lib.Taylor.sg e' x * G x e') = fun e' => ∑ x ∈ ({(eO i).1, (eO i).tgt} : Finset (Pt ℤ)),
      YMFlow.Lib.Taylor.sg (eO i) x * (YMFlow.Lib.OneStep.wv j e' * YMFlow.Lib.Taylor.sg e' x * G x e') := funext fun e' => by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by ring
  rw [e1]
  exact h

theorem Bd_nonneg (W : LocalTerms N c Cj) (e : Link ℤ) (M : ℕ) : 0 ≤ Bd W e M :=
  tsum_nonneg fun e' => mul_nonneg (mul_nonneg (YMFlow.Lib.Taylor.dom_nonneg W e e') (by positivity)) (by positivity)

end YMFlow.Lib.Laplace

namespace YMFlow.Lib.Laplace

open YMFlow YMFlow.LocalTerms YMFlow.M3
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

theorem tcM0_HH (W : LocalTerms N c Cj) (X : Lie N) (e e' : Link ℤ) (γ δ : LieIdx N) :
    YMFlow.Lib.Taylor.tcM 0 (YMFlow.Lib.Taylor.HH W X e e') γ δ = HS W e e' (lieBasis N γ) (lieBasis N δ) := by
  rw [show YMFlow.Lib.Taylor.tcM 0 (YMFlow.Lib.Taylor.HH W X e e') γ δ = YMFlow.Lib.Taylor.HH W X e e' 0 γ δ from YMFlow.Lib.Taylor.taylorCoeff_zero_eq _, HH_zero]

end YMFlow.Lib.Laplace

namespace YMFlow.Lib.Laplace

open Filter Topology
open YMFlow YMFlow.LocalTerms
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

theorem norm_deriv_phiT_le (W : LocalTerms N c Cj) (e : Link ℤ) (Y : Lie N)
    (p : Pt ℤ × Finset (Link ℤ)) (V : Field ℤ (SU N)) :
    ‖fderiv ℝ (chart (YMFlow.Lib.Series.fT W p) (YMFlow.Lib.Misc.supp p) V) 0 (YMFlow.Lib.Taylor.rT (YMFlow.Lib.Misc.supp p) (atLink e Y))‖ ≤
      ‖Y‖ * (if e ∈ YMFlow.Lib.Misc.supp p then (cNorm (W.a p.2) p.2 1).toReal else 0) := by
  have h1 : ‖fderiv ℝ (chart (YMFlow.Lib.Series.fT W p) (YMFlow.Lib.Misc.supp p) V) 0‖ ≤ (cNorm (W.a p.2) p.2 1).toReal := by
    rw [← norm_iteratedFDeriv_one]
    exact (YMFlow.Lib.Taylor.norm_derivX_le_cNorm _ _ (YMFlow.Lib.Taylor.cNorm_hT_ne_top W p 1) V le_rfl).trans (YMFlow.Lib.Taylor.cNorm_hT_toReal_le W p le_rfl)
  refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
  have h2 := norm_rT_atLink_le e Y (YMFlow.Lib.Misc.supp p)
  have hc : 0 ≤ (cNorm (W.a p.2) p.2 1).toReal := ENNReal.toReal_nonneg
  split_ifs at h2 ⊢
  · calc _ ≤ (cNorm (W.a p.2) p.2 1).toReal * ‖Y‖ := mul_le_mul h1 h2 (norm_nonneg _) hc
      _ = _ := mul_comm _ _
  · have : ‖YMFlow.Lib.Taylor.rT (YMFlow.Lib.Misc.supp p) (atLink e Y)‖ = 0 := le_antisymm h2 (norm_nonneg _)
    rw [this, mul_zero, mul_zero]

end YMFlow.Lib.Laplace

namespace YMFlow.Lib.Laplace

open YMFlow YMFlow.LocalTerms
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

theorem hessian_eq_HS (W : LocalTerms N c Cj) (e e' : Link ℤ) (X Y : Lie N) :
    W.hessian e e' X Y = HS W e e' X Y := by
  unfold LocalTerms.hessian HS
  let g : Pt ℤ × Finset (Link ℤ) → ℝ := fun p => YMFlow.Lib.Taylor.hess2 (YMFlow.Lib.Series.fT W p) 1 (atLink e X) (atLink e' Y)
  have hterm : ∀ t : HessIdx e e', W.hessTerm e e' X Y t = g t.1 := by
    intro t
    unfold LocalTerms.hessTerm
    rw [derivX_two_single (W.dep t.1.2) (W.smooth t.1.2) t.2.1 t.2.2]
    have h := YMFlow.Lib.Taylor.hess2_translate (W.a t.1.2) t.1.1 1 (e.1 - t.1.1, e.2) (e'.1 - t.1.1, e'.2) X Y
    have h1 : YMFlow.Lib.Misc.tl t.1.1 (e.1 - t.1.1, e.2) = e := by simp [YMFlow.Lib.Misc.tl]
    have h2 : YMFlow.Lib.Misc.tl t.1.1 (e'.1 - t.1.1, e'.2) = e' := by simp [YMFlow.Lib.Misc.tl]
    rw [h1, h2, translate_one] at h
    exact h.symm
  rw [tsum_congr hterm]
  refine tsum_subtype_eq_of_support_subset (f := g)
    (s := {t : Pt ℤ × Finset (Link ℤ) | (e.1 - t.1, e.2) ∈ t.2 ∧ (e'.1 - t.1, e'.2) ∈ t.2}) ?_
  intro p hp
  by_contra hc
  apply hp
  simp only [Set.mem_setOf_eq, not_and_or] at hc
  rcases hc with h | h
  · exact YMFlow.Lib.Taylor.hess2_eq_zero_left (YMFlow.Lib.Taylor.hT_dep W p) (YMFlow.Lib.Taylor.hT_smooth W p) _ (fun h' => h ((YMFlow.Lib.Torus.mem_shiftLinks _ _ _).1 h')) _ _
  · exact YMFlow.Lib.Taylor.hess2_eq_zero_right (YMFlow.Lib.Taylor.hT_dep W p) (YMFlow.Lib.Taylor.hT_smooth W p) _ (fun h' => h ((YMFlow.Lib.Torus.mem_shiftLinks _ _ _).1 h')) _ _

theorem summable_hb (W : LocalTerms N c Cj) (e : Link ℤ) : Summable (YMFlow.Lib.Taylor.hb W e) :=
  (YMFlow.Lib.Taylor.summable_hb_weight W e 0).congr fun e' => by rw [pow_zero, mul_one]

end YMFlow.Lib.Laplace

namespace YMFlow.Lib.Laplace

open YMFlow YMFlow.LocalTerms YMFlow.M3
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

theorem summable_Bd (W : LocalTerms N c Cj) (e : Link ℤ) (M : ℕ) :
    Summable fun e' => YMFlow.Lib.Taylor.dom W e e' * (1 + ‖YMFlow.Lib.Misc.dv e e'‖) ^ M * 4 ^ M :=
  (YMFlow.Lib.Taylor.summable_dom_weight W e M).mul_right _

end YMFlow.Lib.Laplace

namespace YMFlow.Lib.Laplace

open Filter Topology
open YMFlow YMFlow.LocalTerms
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

theorem phiT_eq (W : LocalTerms N c Cj) (U : Field ℤ (SU N)) (A : Field ℤ (Lie N))
    (p : Pt ℤ × Finset (Link ℤ)) (s₀ σ : ℝ) :
    YMFlow.Lib.Series.phi W U A p (s₀ + σ) = chart (YMFlow.Lib.Series.fT W p) (YMFlow.Lib.Misc.supp p) (expMul (s₀ • A) U) (σ • YMFlow.Lib.Taylor.rT (YMFlow.Lib.Misc.supp p) A) - YMFlow.Lib.Series.fT W p U := by
  unfold YMFlow.Lib.Series.phi chart
  congr 1
  apply YMFlow.Lib.Taylor.hT_dep W p
  intro e he
  have he' : e ∈ YMFlow.Lib.Misc.supp p := he
  simp only [expMul, extendZero, he', dite_true, Pi.smul_apply, YMFlow.Lib.Taylor.rT, LinearMap.coe_mk, AddHom.coe_mk]
  rw [YMFlow.Lib.Torus.expSU_add_smul (A e) s₀ σ, mul_assoc]

theorem phiT_hasDerivAt (W : LocalTerms N c Cj) (U : Field ℤ (SU N)) (A : Field ℤ (Lie N))
    (p : Pt ℤ × Finset (Link ℤ)) (s₀ : ℝ) :
    HasDerivAt (YMFlow.Lib.Series.phi W U A p) (fderiv ℝ (chart (YMFlow.Lib.Series.fT W p) (YMFlow.Lib.Misc.supp p) (expMul (s₀ • A) U)) 0 (YMFlow.Lib.Taylor.rT (YMFlow.Lib.Misc.supp p) A)) s₀ := by
  set G := chart (YMFlow.Lib.Series.fT W p) (YMFlow.Lib.Misc.supp p) (expMul (s₀ • A) U)
  set B := YMFlow.Lib.Taylor.rT (YMFlow.Lib.Misc.supp p) A
  have hG : DifferentiableAt ℝ G 0 := ((YMFlow.Lib.Taylor.hT_smooth W p) (expMul (s₀ • A) U)).differentiableAt (by simp)
  have hL : HasDerivAt (fun σ : ℝ => σ • B) B 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const B
  have hcomp : HasDerivAt (fun σ : ℝ => G (σ • B)) (fderiv ℝ G 0 B) 0 :=
    hG.hasFDerivAt.comp_hasDerivAt_of_eq 0 hL (by simp)
  have h2 : HasDerivAt (fun σ : ℝ => G (σ • B)) (fderiv ℝ G 0 B) (s₀ - s₀) := by
    rw [sub_self]; exact hcomp
  have h3 := (HasDerivAt.comp_sub_const s₀ s₀ h2).sub_const (YMFlow.Lib.Series.fT W p U)
  refine h3.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)
  have := phiT_eq W U A p s₀ (x - s₀)
  rw [add_sub_cancel] at this
  rw [this]

/-- **`Σ_p Dh_p[Y@e] = 0`** when `W(exp(sY1_e)U) - W(U)` is stationary at `0`. -/
theorem tsum_d1_zero (W : LocalTerms N c Cj) (U : Field ℤ (SU N)) (e : Link ℤ) (Y : Lie N)
    (h : HasDerivAt (fun s : ℝ => W.diff U (expMul (s • atLink e Y) U)) 0 0) :
    ∑' p, fderiv ℝ (chart (YMFlow.Lib.Series.fT W p) (YMFlow.Lib.Misc.supp p) U) 0 (YMFlow.Lib.Taylor.rT (YMFlow.Lib.Misc.supp p) (atLink e Y)) = 0 := by
  have hu : Summable fun p : Pt ℤ × Finset (Link ℤ) =>
      ‖Y‖ * (if e ∈ YMFlow.Lib.Misc.supp p then (cNorm (W.a p.2) p.2 1).toReal else 0) :=
    (YMFlow.Lib.Taylor.summable_mem_cNorm W e 1).mul_left _
  have h0 : expMul ((0 : ℝ) • atLink e Y) U = U := by
    funext f; simp [expMul, YMFlow.Lib.SUChart.expSU_zero']
  have hg0 : Summable fun p => YMFlow.Lib.Series.phi W U (atLink e Y) p 0 := by
    have : (fun p => YMFlow.Lib.Series.phi W U (atLink e Y) p 0) = fun _ => 0 := by
      funext p
      simp only [YMFlow.Lib.Series.phi, h0, sub_self]
    rw [this]; exact summable_zero
  have hd := hasDerivAt_tsum hu (fun p y => phiT_hasDerivAt W U (atLink e Y) p y)
    (fun p y => norm_deriv_phiT_le W e Y p _) hg0 0
  have heq : (fun s : ℝ => W.diff U (expMul (s • atLink e Y) U)) = fun s => ∑' p, YMFlow.Lib.Series.phi W U (atLink e Y) p s :=
    rfl
  rw [heq] at h
  have := hd.unique h
  rw [h0] at this
  exact this

end YMFlow.Lib.Laplace

namespace YMFlow.Lib.Laplace

open YMFlow YMFlow.LocalTerms YMFlow.M3
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

theorem tcM_Kt0 (W : LocalTerms N c Cj) {X : Lie N} (hX : ‖X‖ ≤ 1) (i : Dir) (e' : Link ℤ) :
    YMFlow.Lib.Taylor.tcM 0 (fun t => YMFlow.Lib.Taylor.Kt W X t (eO i) e') = YMFlow.Lib.Taylor.tcM 0 (YMFlow.Lib.Taylor.HH W X (eO i) e') := by
  rw [Kt_eO, YMFlow.Lib.Taylor.tcM_mul (YMFlow.Lib.Taylor.HH_smooth W hX _ _) (YMFlow.Lib.Taylor.smoothM_Ex X _) (by norm_num), Finset.sum_range_one, tcM_Ex0,
    Matrix.mul_one]

theorem tcM_Kt1 (W : LocalTerms N c Cj) {X : Lie N} (hX : ‖X‖ ≤ 1) (i : Dir) (e' : Link ℤ) :
    YMFlow.Lib.Taylor.tcM 1 (fun t => YMFlow.Lib.Taylor.Kt W X t (eO i) e') =
      YMFlow.Lib.Taylor.tcM 0 (YMFlow.Lib.Taylor.HH W X (eO i) e') * (YMFlow.Lib.Taylor.theta e' • adMat X) + YMFlow.Lib.Taylor.tcM 1 (YMFlow.Lib.Taylor.HH W X (eO i) e') := by
  rw [Kt_eO, YMFlow.Lib.Taylor.tcM_mul (YMFlow.Lib.Taylor.HH_smooth W hX _ _) (YMFlow.Lib.Taylor.smoothM_Ex X _) (by norm_num), Finset.sum_range_succ,
    Finset.sum_range_one, Nat.sub_zero, Nat.sub_self, tcM_Ex0, tcM_Ex1, Matrix.mul_one]

end YMFlow.Lib.Laplace

namespace YMFlow.Lib.Laplace

open YMFlow YMFlow.LocalTerms
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

theorem abs_HS_le (W : LocalTerms N c Cj) (e e' : Link ℤ) (γ δ : LieIdx N) :
    |HS W e e' (lieBasis N γ) (lieBasis N δ)| ≤ YMFlow.Lib.Taylor.hb W e e' := by
  have h := YMFlow.Lib.Taylor.abs_tcM_HH_le W (X := 0) (by rw [norm_zero]; exact zero_le_one) e e' (l := 0) (by norm_num) γ δ
  rw [← HH_zero W 0 e e' γ δ]
  have e0 : YMFlow.Lib.Taylor.tcM 0 (YMFlow.Lib.Taylor.HH W 0 e e') γ δ = YMFlow.Lib.Taylor.HH W 0 e e' 0 γ δ := YMFlow.Lib.Taylor.taylorCoeff_zero_eq _
  rwa [e0] at h

theorem summable_HS (W : LocalTerms N c Cj) (e : Link ℤ) (γ δ : LieIdx N) :
    Summable fun e' => HS W e e' (lieBasis N γ) (lieBasis N δ) :=
  Summable.of_norm_bounded (summable_hb W e) fun e' => by
    rw [Real.norm_eq_abs]; exact abs_HS_le W e e' γ δ

end YMFlow.Lib.Laplace

namespace YMFlow.Lib.Laplace

open YMFlow YMFlow.LocalTerms YMFlow.M3
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}
variable {ε : ℝ} {K : Construction N ε} {q : ℕ}

theorem summable_exp_HS (W : LocalTerms N c Cj) (i i' : Dir) (k : Dir → ℝ) (α : LieIdx N) :
    Summable fun e' => Complex.exp (-(Complex.I * (YMFlow.Lib.Torus.Ld (YMFlow.Lib.Misc.dv (eO i) e') k : ℂ))) *
      ((YMFlow.Lib.OneStep.wv i' e' * HS W (eO i) e' (lieBasis N α) (lieBasis N α) : ℝ) : ℂ) := by
  refine Summable.of_norm_bounded (summable_hb W (eO i)) fun e' => ?_
  rw [norm_mul, show -(Complex.I * (YMFlow.Lib.Torus.Ld (YMFlow.Lib.Misc.dv (eO i) e') k : ℂ)) = Complex.I * ((-(YMFlow.Lib.Torus.Ld (YMFlow.Lib.Misc.dv (eO i) e') k) : ℝ) : ℂ)
    by push_cast; ring, Complex.norm_exp_I_mul_ofReal, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (YMFlow.Lib.OneStep.abs_wv_le i' e')).trans (abs_HS_le W _ _ α α)

end YMFlow.Lib.Laplace

namespace YMFlow.Lib.Laplace

open YMFlow YMFlow.LocalTerms YMFlow.M3
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

/-- `σ(f) = ι(f) + e_i`. -/
def sigF (i : Dir) (f : Link ℤ) : Link ℤ := YMFlow.Lib.Misc.tl (unit i) (YMFlow.Lib.Torus.flipLink f)

theorem eO_sig (i : Dir) : sigF i (eO i) = eO i := by
  simp only [sigF, YMFlow.Lib.Torus.flipLink, eO, YMFlow.Lib.Misc.tl, neg_zero, zero_sub, neg_add_cancel]

theorem sigF_sigF (i : Dir) (f : Link ℤ) : sigF i (sigF i f) = f := by
  have h : ∀ g : Link ℤ, YMFlow.Lib.Torus.flipLink (YMFlow.Lib.Misc.tl (unit i) g) = YMFlow.Lib.Misc.tl (-unit i) (YMFlow.Lib.Torus.flipLink g) := fun g => by
    simp only [YMFlow.Lib.Torus.flipLink, YMFlow.Lib.Misc.tl, Prod.mk.injEq, and_true]
    abel
  rw [sigF, sigF, h, YMFlow.Lib.Resolvent.linkInv_linkInv]
  simp [YMFlow.Lib.Misc.tl]

/-- `σ` as an equivalence. -/
def sig (i : Dir) : Link ℤ ≃ Link ℤ := Function.Involutive.toPerm (sigF i) (sigF_sigF i)

theorem sig_apply (i : Dir) (f : Link ℤ) : sig i f = sigF i f := rfl

theorem wv_sig (i i' : Dir) (f : Link ℤ) : YMFlow.Lib.OneStep.wv i' (sig i f) = YMFlow.Lib.OneStep.wv i' f := rfl

theorem cf_eq_tc (W : LocalTerms N c Cj) {X : Lie N} (hX : ‖X‖ ≤ 1) (j : Fin 3) (e e' : Link ℤ) (α β : LieIdx N) :
    taylorCoeff j (fun t => (Kker W X + (Dker0 X).mul (Dker0 X).adj).frame X linkSites linkSites t e e' α β) =
      cf W X j e e' α β :=
  YMFlow.Lib.Taylor.tc_frame X _ _ e e' (fun n => YMFlow.Lib.Taylor.P_eq W hX n e e') (YMFlow.Lib.Taylor.smoothM_Ptt W hX e e') (by omega) α β

theorem midpt_eO (i a : Dir) : midpt (eO i) a = (1 / 2) * ((unit i : Pt ℤ) a : ℝ) := by
  rw [YMFlow.Lib.Torus.unit_apply']
  simp only [midpt, eO, ptR, Pi.add_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, Pi.zero_apply,
    Int.cast_zero, zero_add]

theorem sum_unit (k : Dir → ℝ) (j : Dir) : ∑ a, k a * ((unit j : Pt ℤ) a : ℝ) = k j := by
  simp [YMFlow.Lib.Torus.unit_apply']

theorem midpt_link (z : Pt ℤ) (i' a : Dir) :
    midpt ((z, i') : Link ℤ) a = (z a : ℝ) + (1 / 2) * ((unit i' : Pt ℤ) a : ℝ) := by
  rw [YMFlow.Lib.Torus.unit_apply']
  simp only [midpt, ptR, Pi.add_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]

theorem Ld_dv (i i' : Dir) (z : Pt ℤ) (k : Dir → ℝ) :
    YMFlow.Lib.Torus.Ld (YMFlow.Lib.Misc.dv (eO i) (z, i')) k = (k i - k i') / 2 - ∑ a, k a * (z a : ℝ) := by
  rw [YMFlow.Lib.Torus.Ld_apply]
  have h : ∀ a, k a * YMFlow.Lib.Misc.dv (eO i) (z, i') a = (1 / 2) * (k a * ((unit i : Pt ℤ) a : ℝ)) - k a * (z a : ℝ) -
      (1 / 2) * (k a * ((unit i' : Pt ℤ) a : ℝ)) := fun a => by
    simp only [YMFlow.Lib.Misc.dv, Pi.sub_apply, midpt_eO, midpt_link]; ring
  simp only [h, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_unit]
  ring

theorem exp_Ld_dv (i i' : Dir) (z : Pt ℤ) (k : Dir → ℝ) :
    Complex.exp (-(Complex.I * (YMFlow.Lib.Torus.Ld (YMFlow.Lib.Misc.dv (eO i) (z, i')) k : ℂ))) = phs k i i' * Ez k z := by
  rw [Ld_dv, Ez_eq, phs, ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem tsum_wv (i i' : Dir) (k : Dir → ℝ) (h : Link ℤ → ℝ) :
    ∑' e', Complex.exp (-(Complex.I * (YMFlow.Lib.Torus.Ld (YMFlow.Lib.Misc.dv (eO i) e') k : ℂ))) * ((YMFlow.Lib.OneStep.wv i' e' * h e' : ℝ) : ℂ) =
      phs k i i' * ∑' z, (h (z, i') : ℂ) * Ez k z := by
  rw [← (inj_link i').tsum_eq]
  · rw [← tsum_mul_left]
    refine tsum_congr fun z => ?_
    rw [exp_Ld_dv, YMFlow.Lib.OneStep.wv, if_pos rfl, one_mul]
    ring
  · intro e' he'
    refine ⟨e'.1, ?_⟩
    by_contra hc
    apply he'
    have h2 : e'.2 ≠ i' := fun h2 => hc (by rw [← h2])
    simp [YMFlow.Lib.OneStep.wv, h2]

end YMFlow.Lib.Laplace

namespace YMFlow.Lib.Laplace

open YMFlow YMFlow.LocalTerms YMFlow.M3
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}
variable {ε : ℝ} {K : Construction N ε} {q : ℕ}

theorem abs_coord_le_Rr {x : Pt ℤ} {f : Link ℤ} (h : f ∈ YMFlow.Lib.Misc.sL x) (a : Dir) : |(x a : ℝ)| ≤ YMFlow.Lib.Taylor.Rr f := by
  have h1 := YMFlow.Lib.LatticeSym.abs_le_pdist f.1 a
  unfold YMFlow.Lib.Taylor.Rr
  rcases YMFlow.Lib.Misc.mem_Sx_iff.1 h with h | h
  · subst h; linarith
  · subst h
    simp only [Link.tgt, Pi.add_apply, Int.cast_add, YMFlow.Lib.Torus.unit_apply']
    refine (abs_add_le _ _).trans ?_
    split_ifs <;> simp <;> linarith

theorem tgt_sub_fst (f : Link ℤ) (i' : Dir) : (f.tgt i' : ℝ) - (f.1 i' : ℝ) = YMFlow.Lib.OneStep.wv i' f := by
  simp only [Link.tgt, Pi.add_apply, Int.cast_add, add_sub_cancel_left, YMFlow.Lib.Torus.unit_apply', YMFlow.Lib.OneStep.wv]
  by_cases h : f.2 = i'
  · simp [h]
  · simp [h, Ne.symm h]

end YMFlow.Lib.Laplace

namespace YMFlow.Lib.Laplace

open YMFlow YMFlow.LocalTerms YMFlow.M3
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ} {ε : ℝ} {K : Construction N ε} {q : ℕ}

theorem midpt_d (i : Dir) (f : Link ℤ) (a : Dir) :
    midpt f a = (1 / 2) * ((unit i : Pt ℤ) a : ℝ) - YMFlow.Lib.Misc.dv (eO i) f a := by
  simp only [YMFlow.Lib.Misc.dv, Pi.sub_apply, midpt_eO]; ring

theorem fst_coord (f : Link ℤ) (a : Dir) : (f.1 a : ℝ) = midpt f a - (1 / 2) * ((unit f.2 : Pt ℤ) a : ℝ) := by
  rw [YMFlow.Lib.Torus.unit_apply']
  simp only [midpt, ptR, Pi.add_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
  ring

theorem tgt_coord (f : Link ℤ) (a : Dir) : (f.tgt a : ℝ) = midpt f a + (1 / 2) * ((unit f.2 : Pt ℤ) a : ℝ) := by
  rw [Link.tgt, Pi.add_apply, Int.cast_add, fst_coord]; ring

theorem aE_col (i : Dir) {j : Dir} {f : Link ℤ} (h : f.2 = j) :
    YMFlow.Lib.Taylor.aE (eO i) f = -1 / 2 * ((((unit i : Pt ℤ) 0 : ℝ) - YMFlow.Lib.Misc.dv (eO i) f 0) * (0 - YMFlow.Lib.Misc.dv (eO i) f 1)) +
      (if j = 1 then 1 / 2 else 0) * (((1 / 2) * ((unit i : Pt ℤ) 0 : ℝ) - (1 / 2) * ((unit j : Pt ℤ) 0 : ℝ)) -
        YMFlow.Lib.Misc.dv (eO i) f 0) := by
  subst h
  unfold YMFlow.Lib.Taylor.aE YMFlow.Lib.Taylor.rho
  rw [theta_eO, YMFlow.Lib.Taylor.theta, YMFlow.Lib.Laplace.th1, midpt_eO, midpt_eO, midpt_d i f 0, midpt_d i f 1]
  split_ifs
  · rw [fst_coord, midpt_d i f 0]; ring
  · ring

theorem P_col (i i' : Dir) {f : Link ℤ} (h : f.2 = 1) :
    (f.1 0 : ℝ) * (f.tgt i' : ℝ) = 1 * ((((1 / 2) * ((unit i : Pt ℤ) 0 : ℝ) - (1 / 2) * ((unit 1 : Pt ℤ) 0 : ℝ)) -
      YMFlow.Lib.Misc.dv (eO i) f 0) * (((1 / 2) * ((unit i : Pt ℤ) i' : ℝ) + (1 / 2) * ((unit 1 : Pt ℤ) i' : ℝ)) -
        YMFlow.Lib.Misc.dv (eO i) f i')) + 0 * (0 - YMFlow.Lib.Misc.dv (eO i) f 0) := by
  rw [fst_coord, tgt_coord, midpt_d i f 0, midpt_d i f i', h]; ring

end YMFlow.Lib.Laplace

namespace YMFlow.Lib.Laplace

open YMFlow YMFlow.LocalTerms YMFlow.M3
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}
variable {ε : ℝ} {K : Construction N ε} {q : ℕ}

theorem rx_tgt (f : Link ℤ) : rx f f.tgt = YMFlow.Lib.Taylor.theta f := (YMFlow.Lib.Taylor.theta_tgt f).symm

theorem abs_rx_add_le {x : Pt ℤ} {f : Link ℤ} (h : f ∈ YMFlow.Lib.Misc.sL x) : |rx f x + YMFlow.Lib.Taylor.theta f| ≤ 2 * YMFlow.Lib.Taylor.Rr f := by
  have ht := YMFlow.Lib.Taylor.abs_theta_le f
  rcases YMFlow.Lib.Misc.mem_Sx_iff.1 h with h | h
  · subst h; rw [rx_fst, neg_add_cancel, abs_zero]; linarith [YMFlow.Lib.Taylor.two_le_Rr f]
  · subst h; rw [rx_tgt, ← two_mul, abs_mul, abs_two]; linarith

end YMFlow.Lib.Laplace

namespace YMFlow.Lib.Laplace

open YMFlow YMFlow.LocalTerms YMFlow.M3
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

theorem dv_sig (i : Dir) (f : Link ℤ) : YMFlow.Lib.Misc.dv (eO i) (sig i f) = -YMFlow.Lib.Misc.dv (eO i) f := by
  funext a
  simp only [YMFlow.Lib.Misc.dv, sig_apply, sigF, Pi.sub_apply, Pi.neg_apply, YMFlow.Lib.Taylor.midpt_shL, YMFlow.Lib.Taylor.midpt_linkInv, midpt_eO]
  ring

end YMFlow.Lib.Laplace

namespace YMFlow.Lib.Laplace

open YMFlow YMFlow.LocalTerms
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

theorem coverForm_two (W : LocalTerms N c Cj) (e e' : Link ℤ) (X Y : Lie N) :
    coverForm W.a 2 one_le_two ![e, e'] ![X, Y] = HS W e e' X Y := by
  have hsm := Summable.of_norm (E := ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Lie N) ℝ)
    (f := fun t : Pt ℤ × Finset (Link ℤ) =>
      derivForm (fun U => W.a t.2 (translate t.1 U)) (shiftLinks t.1 t.2) 2 ![e, e'])
    (YMFlow.Lib.OneStep.coverForm_summable W ![e, e'])
  show (∑' t : Pt ℤ × Finset (Link ℤ),
      derivForm (fun U => W.a t.2 (translate t.1 U)) (shiftLinks t.1 t.2) 2 ![e, e']) ![X, Y] = _
  rw [ContinuousMultilinearMap.tsum_eval hsm]
  exact tsum_congr fun p => derivForm_two (YMFlow.Lib.Taylor.hT_dep W p) (YMFlow.Lib.Taylor.hT_smooth W p) e e' X Y

end YMFlow.Lib.Laplace

namespace YMFlow.Lib.Laplace

open YMFlow YMFlow.LocalTerms
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}
variable {ε : ℝ} {K : Construction N ε} {q : ℕ}

/-- `Σ_{e'}|K_m(e,e')δ_{γδ} - H(0)(e,e')_{γδ}| ≤ Ce^{-c'm}`. -/
theorem kseq_limit (Fd : M2.PertFlow K q) : ∃ c' C : ℝ, 0 < c' ∧ ∀ (m : ℕ) (e : Link ℤ) (γ δ : LieIdx N),
    Summable (fun e' => |Kseq K.params m e e' * (if γ = δ then 1 else 0) -
      HS (Fd.Winf 0).toLocalTerms e e' (lieBasis N γ) (lieBasis N δ)|) ∧
    ∑' e', |Kseq K.params m e e' * (if γ = δ then 1 else 0) -
      HS (Fd.Winf 0).toLocalTerms e e' (lieBasis N γ) (lieBasis N δ)| ≤ C * Real.exp (-(c' * m)) := by
  obtain ⟨c', ν, hc', hν, -, hl⟩ := Fd.isLimit
  obtain ⟨C, hC⟩ := hl 2 one_le_two
  refine ⟨c', max C 0, hc', fun m e γ δ => ?_⟩
  have hF := (hC m 0).trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right (le_max_left C 0) (Real.exp_pos _).le))
  obtain ⟨hs, hb⟩ := wnorm_row_le hν.le (mul_nonneg (le_max_right _ _) (Real.exp_pos _).le) hF e
  have hpt : ∀ e', |Kseq K.params m e e' * (if γ = δ then 1 else 0) -
      HS (Fd.Winf 0).toLocalTerms e e' (lieBasis N γ) (lieBasis N δ)| ≤
      ‖(coverForm (Fd.W m 0).a 2 one_le_two - coverForm (Fd.Winf 0).a 2 one_le_two) ![e, e']‖ := by
    intro e'
    have h := ContinuousMultilinearMap.le_opNorm
      ((coverForm (Fd.W m 0).a 2 one_le_two - coverForm (Fd.Winf 0).a 2 one_le_two) ![e, e'])
      ![lieBasis N γ, lieBasis N δ]
    rw [Fin.prod_univ_two] at h
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, YMFlow.Lib.SUChart.norm_lieBasis, mul_one] at h
    refine le_of_eq_of_le ?_ h
    rw [Real.norm_eq_abs, Pi.sub_apply, sub_apply,
      coverForm_two (Fd.W m 0).toLocalTerms, coverForm_two (Fd.Winf 0).toLocalTerms,
      ← hessian_eq_HS (Fd.W m 0).toLocalTerms, (Fd.isFlow.2.2.2.1 m).1, YMFlow.Lib.SUChart.Colour.inner_basis]
  exact ⟨Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hpt hs,
    (Summable.tsum_le_tsum hpt (Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hpt hs) hs).trans hb⟩

/-- The off-diagonal entries of `H(0)` vanish. -/
theorem HS_offdiag (Fd : M2.PertFlow K q) (e e' : Link ℤ) {γ δ : LieIdx N} (h : γ ≠ δ) :
    HS (Fd.Winf 0).toLocalTerms e e' (lieBasis N γ) (lieBasis N δ) = 0 := by
  obtain ⟨c', C, hc', hb⟩ := kseq_limit Fd
  refine eq_zero_of_exp (A := C) hc' fun m => ?_
  have h1 := (hb m e γ δ).1
  have h2 : _ ≤ ∑' e', _ := h1.le_tsum e' fun _ _ => abs_nonneg _
  refine le_trans ?_ (h2.trans (hb m e γ δ).2)
  rw [if_neg h, mul_zero, zero_sub, abs_neg]

end YMFlow.Lib.Laplace
