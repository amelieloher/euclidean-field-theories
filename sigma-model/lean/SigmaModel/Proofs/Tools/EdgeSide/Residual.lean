module

public import SigmaModel.Proofs.Tools.EdgeSide.Prediction
public import SigmaModel.Proofs.Tools.EdgeSide.KernelDifference
public import SigmaModel.Proofs.Obs.EdgeMap.ResidualEstimates
public import SigmaModel.Proofs.Obs.EdgeMap.ProductDiff

/-! Fixed-side residual comparison (L962 and L6799–L6804). -/

public section

namespace SigmaModel.Tools.EdgeSide

open ObsEdgeMap ObsFold ObsEnergy

variable {A : ℕ → ℝ} {F : FormClass} {c B : ℝ}

private theorem gradient_exp {g : StepGrid} (hg : g.IsLawful) {a M : ℝ}
    (ha : 0 ≤ a) (hM : 0 ≤ M) (P : Lattice → Lattice → ℝ)
    (hP : ∀ x Y, |P x Y| ≤ M*Real.exp (-a*(g.centreDist x Y/g.side)))
    (e : EdgeOf Lattice) (Y : Lattice) :
    |kerMul (gradKer unitStep) P e Y| ≤
      M*(Real.exp a+1)*Real.exp (-a*(g.centreDist e.1 Y/g.side)) := by
  rcases e with ⟨x,i⟩
  rw [kerMul_grad_left]
  refine (abs_sub _ _).trans ((add_le_add (hP (x+unitStep i) Y) (hP x Y)).trans ?_)
  refine (add_le_add (mul_le_mul_of_nonneg_left (fine_shift_exp hg ha x Y i) hM)
    le_rfl).trans_eq (by ring)

private theorem scaled_lift_diff {g : StepGrid} (hg : g.IsLawful)
    {β₁ β₂ : EdgeCoef} {a c t : ℝ}
    (ha : 0 ≤ a) (hac : a ≤ c) (hd : β₁.DistLe β₂ c t) :
    KernelLe (fun e f : EdgeOf Lattice => euclNorm (e.1-f.1)/g.side) a
      (fun e f => edgeKer β₁ e f-edgeKer β₂ e f) t t := by
  have hs : (1 : ℝ) ≤ g.side := by exact_mod_cast hg.side_pos
  have h (e f : EdgeOf Lattice) :
      a*(euclNorm (e.1-f.1)/g.side) ≤ c*euclNorm (e.1-f.1)+0 := by
    rw [add_zero]
    exact (mul_le_mul_of_nonneg_left (div_le_self (Real.sqrt_nonneg _) hs) ha).trans
      (mul_le_mul_of_nonneg_right hac (Real.sqrt_nonneg _))
  simpa only [Real.exp_zero,one_mul] using kernelLe_weight h (edgeKer_kernelLe hd)

private theorem fine_diff {H₁ H₂ : Input A F c B} (hg : H₁.g = H₂.g)
    {a M N t : ℝ} (ha : 0 ≤ a) (hac : a ≤ c)
    (hM : 0 ≤ M) (hN : 0 ≤ N) (ht : 0 ≤ t)
    (hd : H₁.β.DistLe H₂.β c t)
    (hP : ∀ x Y, |H₁.g.pred H₁.C x Y| ≤ M*Real.exp (-a*(H₁.g.centreDist x Y/H₁.g.side)))
    (hPd : ∀ x Y, |H₁.g.pred H₁.C x Y-H₂.g.pred H₂.C x Y| ≤
      N*t*Real.exp (-a*(H₁.g.centreDist x Y/H₁.g.side))) (e : EdgeOf Lattice) (Y : Lattice) :
    |H₁.fine e Y-H₂.fine e Y| ≤
      ((M+B*N)*(Real.exp a+1))*t*Real.exp (-a*(H₁.g.centreDist e.1 Y/H₁.g.side)) := by
  let D := gradKer unitStep
  let K₁ := edgeKer H₁.β
  let K₂ := edgeKer H₂.β
  let G₁ := kerMul D (H₁.g.pred H₁.C)
  let G₂ := kerMul D (H₂.g.pred H₂.C)
  have hc := ha.trans hac
  have hG₁ := gradient_exp H₁.grid.lawful ha hM _ hP
  have hGd (f : EdgeOf Lattice) (Z : Lattice) :
      |G₁ f Z-G₂ f Z| ≤
        (N*t)*(Real.exp a+1)*Real.exp (-a*(H₁.g.centreDist f.1 Z/H₁.g.side)) := by
    rw [show G₁ f Z-G₂ f Z =
        kerMul D (fun x Y => H₁.g.pred H₁.C x Y-H₂.g.pred H₂.C x Y) f Z from
      congrFun (congrFun (kerMul_sub_right ObsTorus.grad_abs H₁.pred_abs H₂.pred_abs) f) Z]
    exact gradient_exp H₁.grid.lawful ha (mul_nonneg hN ht) _ hPd f Z
  have hk := scaled_lift_diff H₁.grid.lawful ha hac hd
  have hk₂ := H₂.fine_lift_scaled ha hac
  rw [← hg] at hk₂
  have tri (e f : EdgeOf Lattice) (Y : Lattice) :=
    fine_triangle H₁.grid.lawful e.1 f.1 Y
  have h1 := left_product_pointwise (fun e f => K₁ e f-K₂ e f) G₁
    (fun e f => euclNorm (e.1-f.1)/H₁.g.side)
    (fun e Y => H₁.g.centreDist e.1 Y/H₁.g.side)
    (fun e Y => H₁.g.centreDist e.1 Y/H₁.g.side) ha (by positivity) hk hG₁ tri e Y
  have h2 := left_product_pointwise K₂ (fun e Y => G₁ e Y-G₂ e Y)
    (fun e f => euclNorm (e.1-f.1)/H₁.g.side)
    (fun e Y => H₁.g.centreDist e.1 Y/H₁.g.side)
    (fun e Y => H₁.g.centreDist e.1 Y/H₁.g.side) ha (by positivity) hk₂ hGd tri e Y
  change |kerMul K₁ G₁ e Y-kerMul K₂ G₂ e Y| ≤ _
  rw [kerMul_sub_split (lift_abs hc H₁.lift.bound) (lift_abs hc H₂.lift.bound)
    H₁.grad_pred_abs H₂.grad_pred_abs]
  exact (abs_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))

private theorem coarse_diff_weighted {H₁ H₂ : Input A F c B} {a t : ℝ}
    (ha : 0 ≤ a) (hac : a ≤ c) (ht : 0 ≤ t) (hd : H₁.β'.DistLe H₂.β' c t) :
    KernelLe (fun e : EdgeOf Lattice => fun y => euclNorm (e.1-y)) a
      (fun e Y => H₁.coarse e Y-H₂.coarse e Y)
      (t*(2*Real.exp a)) (t*(4*Real.exp a)) := by
  have hc := ha.trans hac
  have hβ := kernelLe_mono (d := fun e f : EdgeOf Lattice => euclNorm (e.1-f.1))
    (fun _ _ => Real.sqrt_nonneg _) hac le_rfl le_rfl
    (edgeKer_kernelLe hd)
  have hβ' : KernelLe (fun e f : EdgeOf Lattice => Periods.plane.dist e.1 f.1) a
      (fun e f => edgeKer H₁.β' e f-edgeKer H₂.β' e f) t t := by
    have he (e f : EdgeOf Lattice) : Periods.plane.dist e.1 f.1 = euclNorm (e.1-f.1) := by
      rw [plane_dist, euclNorm_sub_comm f.1 e.1]
    simpa only [he] using hβ
  have h := weighted_mul Periods.plane Prod.fst Prod.fst id ha ht ht
    (by positivity) (by positivity) hβ' (grad_bound Periods.plane ha)
  have he : Periods.plane.step = unitStep := by funext i; rfl
  have hh := kerMul_sub_left (lift_abs hc H₁.lift'.bound)
    (lift_abs hc H₂.lift'.bound) ObsTorus.grad_abs
  rw [Input.coarse,Input.coarse,hh]
  simpa only [plane_dist,euclNorm_sub_comm,id_eq,he] using h.2

private theorem pre_coarse_diff {H₁ H₂ : Input A F c B} (hg : H₁.g = H₂.g)
    {a t : ℝ} (ha : 0 ≤ a) (hac : a ≤ c) (ht : 0 ≤ t)
    (hd : H₁.β'.DistLe H₂.β' c t) (e : EdgeOf Lattice) (Y : Lattice) :
    |kerMul (preMap H₁.g) H₁.coarse e Y-kerMul (preMap H₂.g) H₂.coarse e Y| ≤
      (4*Real.exp a*(Real.exp (13*a)*max 1 (A 2)))*t*
        Real.exp (-a*(H₁.g.centreDist e.1 Y/H₁.g.side)) := by
  have hc := ha.trans hac
  have hco₁ : AbsBound H₁.coarse := ((lift_abs hc H₁.lift'.bound).mul ObsTorus.grad_abs).2
  have hco₂ : AbsBound H₂.coarse := ((lift_abs hc H₂.lift'.bound).mul ObsTorus.grad_abs).2
  have hpre (e f : EdgeOf Lattice) :
      |preMap H₁.g e f| ≤ (Real.exp (13*a)*max 1 (A 2))*
        Real.exp (-a*(H₁.g.centreDist e.1 f.1/H₁.g.side)) := by
    rcases e with ⟨x,i⟩
    have h := preMap_exp_bound H₁.grid ha [] (by simp) x i f
    simp only [latticeDiff,List.length_nil,zero_add,pow_one] at h
    refine h.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
    exact div_le_self (by positivity) (by exact_mod_cast H₁.grid.lawful.side_pos)
  have h := right_product_pointwise (preMap H₁.g) (fun e Y => H₁.coarse e Y-H₂.coarse e Y)
    (fun e f => H₁.g.centreDist e.1 f.1/H₁.g.side)
    (fun f Y => euclNorm (f.1-Y)) (fun e Y => H₁.g.centreDist e.1 Y/H₁.g.side)
    ha (by positivity) (coarse_diff_weighted ha hac ht hd) hpre
    (fun e f Y => coarse_triangle H₁.grid.lawful e.1 f.1 Y) e Y
  rw [← hg]
  rw [show kerMul (preMap H₁.g) H₁.coarse e Y-kerMul (preMap H₁.g) H₂.coarse e Y =
      kerMul (preMap H₁.g) (fun e Y => H₁.coarse e Y-H₂.coarse e Y) e Y from
    congrFun (congrFun (kerMul_sub_right (preMap_abs H₁.grid) hco₁ hco₂) e) Y]
  exact h.trans_eq (by ring)

private theorem residual_diff_bound {H₁ H₂ : Input A F c B} (hg : H₁.g = H₂.g)
    {a M N t : ℝ} (ha : 0 ≤ a) (hac : a ≤ c)
    (hM : 0 ≤ M) (hN : 0 ≤ N) (ht : 0 ≤ t)
    (hd : H₁.β.DistLe H₂.β c t) (hd' : H₁.β'.DistLe H₂.β' c t)
    (hP : ∀ x Y, |H₁.g.pred H₁.C x Y| ≤ M*Real.exp (-a*(H₁.g.centreDist x Y/H₁.g.side)))
    (hPd : ∀ x Y, |H₁.g.pred H₁.C x Y-H₂.g.pred H₂.C x Y| ≤
      N*t*Real.exp (-a*(H₁.g.centreDist x Y/H₁.g.side))) (e : EdgeOf Lattice) (Y : Lattice) :
    |H₁.residual e Y-H₂.residual e Y| ≤
      ((M+B*N)*(Real.exp a+1)+4*Real.exp a*(Real.exp (13*a)*max 1 (A 2)))*t*
        Real.exp (-a*(H₁.g.centreDist e.1 Y/H₁.g.side)) := by
  unfold Input.residual
  rw [show H₁.fine e Y-kerMul (preMap H₁.g) H₁.coarse e Y-
      (H₂.fine e Y-kerMul (preMap H₂.g) H₂.coarse e Y) =
      (H₁.fine e Y-H₂.fine e Y)-
        (kerMul (preMap H₁.g) H₁.coarse e Y-kerMul (preMap H₂.g) H₂.coarse e Y) by ring]
  exact (abs_sub _ _).trans ((add_le_add
    (fine_diff hg ha hac hM hN ht hd hP hPd e Y)
    (pre_coarse_diff hg ha hac ht hd' e Y)).trans_eq (by ring))

/-- Fixed-side Lipschitz decay of the divergence-free residual. -/
theorem residual_diff (A : ℕ → ℝ) (F : FormClass) (c B : ℝ) (hc : 0 < c) (hB : 0 < B) :
    ∃ a : ℝ, 0 < a ∧ ∃ ℓ₀ : ℕ, ∀ ℓ : ℕ, ℓ₀ ≤ ℓ → ∃ M : ℝ, 0 < M ∧
      ∀ (H₁ H₂ : Input A F c B) (t : ℝ), H₁.g = H₂.g → H₁.g.side = ℓ →
        FormDistLe H₁.κ H₂.κ F.rate t → H₁.β.DistLe H₂.β c t →
        H₁.β'.DistLe H₂.β' c t → ∀ e Y,
        |H₁.residual e Y-H₂.residual e Y| ≤
          M*t*Real.exp (-a*(H₁.g.centreDist e.1 Y/H₁.g.side)) := by
  obtain ⟨aP,MP,NP,haP,hMP,hpred⟩ := Prediction.proof A F
  obtain ⟨aD,haD,ND,hDiff⟩ := prediction_diff A F
  let a := min c (min aP aD)
  have ha : 0 < a := lt_min hc (lt_min haP haD)
  have hac : a ≤ c := min_le_left _ _
  have haP' : a ≤ aP := (min_le_right _ _).trans (min_le_left _ _)
  have haD' : a ≤ aD := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨a,ha,max NP ND,?_⟩
  intro ℓ hℓ
  obtain ⟨N,hN,hNbound⟩ := hDiff ℓ ((le_max_right _ _).trans hℓ)
  refine ⟨(MP+B*N)*(Real.exp a+1)+4*Real.exp a*(Real.exp (13*a)*max 1 (A 2)),
    by positivity,?_⟩
  intro H₁ H₂ t hg hside hd hdβ hdβ' e Y
  have ht : 0 ≤ t := by simpa using hd ∅
  have hL : NP ≤ H₁.g.side := hside ▸ ((le_max_left _ _).trans hℓ)
  have hp := (hpred H₁.g H₁.grid hL H₁.κ H₁.C H₁.form H₁.cov).1 [] (by simp)
  have hP (x Y : Lattice) :
      |H₁.g.pred H₁.C x Y| ≤ MP*Real.exp (-a*(H₁.g.centreDist x Y/H₁.g.side)) := by
    have hh := pointwise_of_kernelLe hp x Y
    simp only [latticeDiff,List.length_nil,pow_zero,div_one] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg haP')
        (div_nonneg (Real.sqrt_nonneg _) (Nat.cast_nonneg _)))) hMP.le)
  have hC₂ : H₁.g.IsCovariance H₂.κ H₂.C := by
    rw [hg]
    exact H₂.cov
  have hPd (x Y : Lattice) :
      |H₁.g.pred H₁.C x Y-H₂.g.pred H₂.C x Y| ≤
      N*t*Real.exp (-a*(H₁.g.centreDist x Y/H₁.g.side)) := by
    have h := hNbound H₁.g H₁.κ H₂.κ H₁.C H₂.C t H₁.grid hside H₁.form H₂.form
      H₁.cov hC₂ hd x Y
    rw [hg] at h
    rw [hg]
    exact h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg haD')
        (div_nonneg (Real.sqrt_nonneg _) (Nat.cast_nonneg _)))) (mul_nonneg hN.le ht))
  exact residual_diff_bound hg ha.le hac hMP.le hN.le ht hdβ hdβ' hP hPd e Y

end SigmaModel.Tools.EdgeSide
