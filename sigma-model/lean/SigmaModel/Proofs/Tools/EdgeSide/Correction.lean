module

public import SigmaModel.Proofs.Tools.EdgeSide.StreamComparison
public import SigmaModel.Proofs.Tools.EdgeSide.Inverse
public import SigmaModel.Proofs.Tools.EdgeSide.PathBounds
public import SigmaModel.Proofs.Obs.EdgeMap.CoarseCorrection

/-! Comparison of the path and inverse correction kernels, L975–L980 and L6804. -/

public section

namespace SigmaModel.Tools.EdgeSide

open ObsEdgeMap ObsFold

private theorem exp_mono {g : StepGrid} {a b M : ℝ}
    (hab : a ≤ b) (hM : 0 ≤ M) (x Y : Lattice) :
    M*Real.exp (-b*(g.centreDist x Y/g.side)) ≤
      M*Real.exp (-a*(g.centreDist x Y/g.side)) :=
  mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg hab)
      (div_nonneg (Real.sqrt_nonneg _) (Nat.cast_nonneg _)))) hM

private theorem curl_inverse_diff {g : StepGrid} (hg : g.IsLawful)
    {a c B M N t : ℝ} (ha : 0 ≤ a) (hac : a ≤ c)
    (hM : 0 ≤ M) (hN : 0 ≤ N) (ht : 0 ≤ t)
    (J₁ J₂ : Lattice → EdgeOf Lattice → ℝ) (I₁ I₂ : EdgeCoef)
    (hJ₁ : ∀ x f, |J₁ x f| ≤ M*Real.exp (-a*(g.centreDist x f.1/g.side)))
    (hJ₂ : ∀ x f, |J₂ x f| ≤ M*Real.exp (-a*(g.centreDist x f.1/g.side)))
    (hJd : ∀ x f, |J₁ x f-J₂ x f| ≤ N*t*Real.exp (-a*(g.centreDist x f.1/g.side)))
    (hi₁ : I₁.DistLe 0 c B) (hi₂ : I₂.DistLe 0 c B)
    (hid : KernelLe (fun e f : EdgeOf Lattice => euclNorm (e.1-f.1)) c
      (fun e f => edgeKer I₁ e f-edgeKer I₂ e f) (B^2*t) (B^2*t))
    (e f : EdgeOf Lattice) :
    |kerMul (curlAdj J₁) (edgeKer I₁) e f-kerMul (curlAdj J₂) (edgeKer I₂) e f| ≤
      (B*N+B^2*M)*(1+Real.exp a)*t*Real.exp (-a*(g.centreDist e.1 f.1/g.side)) := by
  let K₁ := curlAdj J₁
  let K₂ := curlAdj J₂
  have hc := ha.trans hac
  have hK₁ := curl_bound hg ha hM J₁ hJ₁
  have hK₂ := curl_bound hg ha hM J₂ hJ₂
  have hKd (e f : EdgeOf Lattice) :
      |K₁ e f-K₂ e f| ≤ N*t*(1+Real.exp a)*Real.exp (-a*(g.centreDist e.1 f.1/g.side)) := by
    change |curlAdj J₁ e f-curlAdj J₂ e f| ≤ _
    rw [curl_sub]
    exact curl_bound hg ha (mul_nonneg hN ht) _ hJd e f
  have hI₁ := kernelLe_mono (d := fun e f : EdgeOf Lattice => euclNorm (e.1-f.1))
    (fun _ _ => Real.sqrt_nonneg _) hac le_rfl le_rfl
    (lift_kernel_bound hi₁)
  have hId := kernelLe_mono (d := fun e f : EdgeOf Lattice => euclNorm (e.1-f.1))
    (fun _ _ => Real.sqrt_nonneg _) hac le_rfl le_rfl hid
  have tri (e f k : EdgeOf Lattice) :=
    coarse_triangle hg e.1 f.1 k.1
  have h1 := right_product_pointwise (fun e f => K₁ e f-K₂ e f) (edgeKer I₁)
    (fun e f => g.centreDist e.1 f.1/g.side) (fun e f => euclNorm (e.1-f.1))
    (fun e f => g.centreDist e.1 f.1/g.side) ha (by positivity) hI₁ hKd tri e f
  have h2 := right_product_pointwise K₂ (fun e f => edgeKer I₁ e f-edgeKer I₂ e f)
    (fun e f => g.centreDist e.1 f.1/g.side) (fun e f => euclNorm (e.1-f.1))
    (fun e f => g.centreDist e.1 f.1/g.side) ha (by positivity) hId hK₂ tri e f
  have hb {K : EdgeOf Lattice → EdgeOf Lattice → ℝ}
      (hK : ∀ e f, |K e f| ≤ M*(1+Real.exp a)*Real.exp (-a*(g.centreDist e.1 f.1/g.side)))
      (e : EdgeOf Lattice) : ∃ S : ℝ, ∀ f, |K e f| ≤ S := by
    refine ⟨M*(1+Real.exp a),fun f => (hK e f).trans ?_⟩
    exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha)
        (div_nonneg (Real.sqrt_nonneg _) (Nat.cast_nonneg _))))
  change |kerMul K₁ (edgeKer I₁) e f-kerMul K₂ (edgeKer I₂) e f| ≤ _
  rw [right_product_sub K₁ K₂ _ _ (hb hK₁) (hb hK₂)
    (lift_abs hc hi₁).col (lift_abs hc hi₂).col]
  exact (abs_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))

/-- Fixed-side Lipschitz decay for the path correction and the final inverse product. -/
theorem correction_diff (A : ℕ → ℝ) (F : FormClass) (c B : ℝ) (hc : 0 < c) (hB : 0 < B) :
    ∃ a : ℝ, 0 < a ∧ ∃ ℓ₀ : ℕ, ∀ ℓ : ℕ, ℓ₀ ≤ ℓ → ∃ M : ℝ, 0 < M ∧
      ∀ (H₁ H₂ : Input A F c B) (t : ℝ), H₁.g = H₂.g → H₁.g.side = ℓ →
        FormDistLe H₁.κ H₂.κ F.rate t → H₁.β.DistLe H₂.β c t →
        H₁.β'.DistLe H₂.β' c t →
        (∀ x f, |H₁.J x f-H₂.J x f| ≤ M*t*Real.exp (-a*(H₁.g.centreDist x f.1/H₁.g.side))) ∧
        ∀ I₁ I₂ : EdgeCoef, I₁.DistLe 0 c B → I₂.DistLe 0 c B →
          kerMul (edgeKer H₁.β') (edgeKer I₁) = kerOne →
          kerMul (edgeKer H₂.β') (edgeKer I₂) = kerOne → ∀ e f,
          |kerMul (curlAdj H₁.J) (edgeKer I₁) e f-
            kerMul (curlAdj H₂.J) (edgeKer I₂) e f| ≤
            M*t*Real.exp (-a*(H₁.g.centreDist e.1 f.1/H₁.g.side)) := by
  obtain ⟨u,P,G,hu,hP,hG,L₀,huniform⟩ := uniform_pred_stream A F c B hc hB
  obtain ⟨p,hp,L₁,hpred⟩ := prediction_diff A F
  obtain ⟨s,hs,L₂,hstream⟩ := stream_diff A F c B hc hB
  let r := min c (min u (min p s))
  have hr : 0 < r := lt_min hc (lt_min hu (lt_min hp hs))
  have hrc : r ≤ c := min_le_left _ _
  have hru : r ≤ u := (min_le_right _ _).trans (min_le_left _ _)
  have hrp : r ≤ p := (min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _))
  have hrs : r ≤ s := (min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _))
  let a := r/10
  have ha : 0 < a := by dsimp [a]; positivity
  have hac : a ≤ c := by dsimp [a]; linarith
  refine ⟨a,ha,max L₀ (max L₁ L₂),?_⟩
  intro ℓ hℓ
  have hL₀ : L₀ ≤ ℓ := (le_max_left _ _).trans hℓ
  have hL₁ : L₁ ≤ ℓ := (le_max_left _ _).trans ((le_max_right _ _).trans hℓ)
  have hL₂ : L₂ ≤ ℓ := (le_max_right _ _).trans ((le_max_right _ _).trans hℓ)
  obtain ⟨U,hU,hUbound⟩ := hpred ℓ hL₁
  obtain ⟨V,hV,hVbound⟩ := hstream ℓ hL₂
  let W := (4/r)*(Real.exp (r/4)*∑' z : Lattice, Real.exp (-(r/4)*euclNorm z))^2
  let K := P*G*W
  let D := (U*G+P*V)*W
  let E := (B*D+B^2*K)*(1+Real.exp a)
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hE : 0 ≤ E := by dsimp [E]; positivity
  refine ⟨1+D+E,by positivity,?_⟩
  intro H₁ H₂ t hg hside hd hdβ hdβ'
  have ht : 0 ≤ t := by simpa using hd ∅
  obtain ⟨hp₁,hg₁⟩ := huniform H₁ (hside ▸ hL₀)
  obtain ⟨hp₂,hg₂⟩ := huniform H₂ (by rw [← hg,hside]; exact hL₀)
  let χ₁ := H₁.g.pred H₁.C
  let χ₂ := H₂.g.pred H₂.C
  have H (i : Bool) (x Y : Lattice) :
      |(if i then χ₁ else χ₂) x Y| ≤ P*Real.exp (-r*(H₁.g.centreDist x Y/H₁.g.side)) := by
    cases i
    · simpa only [χ₂, Bool.false_eq_true, ite_false, hg] using
        (hp₂ x Y).trans (exp_mono hru hP.le x Y)
    · simpa only [χ₁, Bool.true_eq, ite_true] using
        (hp₁ x Y).trans (exp_mono hru hP.le x Y)
  have H' (i : Bool) (x Y : Lattice) :
      |(if i then H₁.Γ else H₂.Γ) x Y| ≤ G*Real.exp (-r*(H₁.g.centreDist x Y/H₁.g.side)) := by
    cases i
    · simpa only [Bool.false_eq_true, ite_false, hg] using
        (hg₂ x Y).trans (exp_mono hru hG.le x Y)
    · simpa only [Bool.true_eq, ite_true] using
        (hg₁ x Y).trans (exp_mono hru hG.le x Y)
  have hC₂ : H₁.g.IsCovariance H₂.κ H₂.C := by
    rw [hg]
    exact H₂.cov
  have hpd (x Y : Lattice) :
      |χ₁ x Y-χ₂ x Y| ≤ U*t*Real.exp (-r*(H₁.g.centreDist x Y/H₁.g.side)) := by
    have h := hUbound H₁.g H₁.κ H₂.κ H₁.C H₂.C t H₁.grid hside H₁.form H₂.form
      H₁.cov hC₂ hd x Y
    dsimp [χ₁,χ₂]
    rw [hg] at h ⊢
    exact h.trans (exp_mono hrp (mul_nonneg hU.le ht) x Y)
  have hgd (x Y : Lattice) :
      |H₁.Γ x Y-H₂.Γ x Y| ≤ V*t*Real.exp (-r*(H₁.g.centreDist x Y/H₁.g.side)) :=
    (hVbound H₁ H₂ t hg hside hd hdβ hdβ' x Y).trans
      (exp_mono hrs (mul_nonneg hV.le ht) x Y)
  have hj₁ (x : Lattice) (f : EdgeOf Lattice) :
      |H₁.J x f| ≤ K*Real.exp (-a*(H₁.g.centreDist x f.1/H₁.g.side)) := by
    have h := (path_product_bound H₁.grid.lawful hr hP.le hG.le χ₁ H₁.Γ
      (H true) (H' true) x f).2
    exact h.trans_eq (by dsimp [K,W,a]; ring)
  have hj₂ (x : Lattice) (f : EdgeOf Lattice) :
      |H₂.J x f| ≤ K*Real.exp (-a*(H₁.g.centreDist x f.1/H₁.g.side)) := by
    have h := (path_product_bound H₁.grid.lawful hr hP.le hG.le χ₂ H₂.Γ
      (H false) (H' false) x f).2
    exact h.trans_eq (by dsimp [K,W,a]; ring)
  have hjd (x : Lattice) (f : EdgeOf Lattice) :
      |H₁.J x f-H₂.J x f| ≤ D*t*Real.exp (-a*(H₁.g.centreDist x f.1/H₁.g.side)) := by
    have h := path_product_difference H₁.grid.lawful hr hP.le hG.le hU.le hV.le ht
      χ₁ χ₂ H₁.Γ H₂.Γ H H' hpd hgd x f
    exact h.trans_eq (by dsimp [D,W,a]; ring)
  constructor
  · intro x f
    exact (hjd x f).trans (by gcongr; linarith)
  · intro I₁ I₂ hi₁ hi₂ he₁ he₂ e f
    have hid := inverse_diff hc hB H₁.lift' H₂.lift' hdβ' hi₁ hi₂ he₁ he₂
    have h := curl_inverse_diff H₁.grid.lawful ha.le hac hK hD ht H₁.J H₂.J
      I₁ I₂ hj₁ hj₂ hjd hi₁ hi₂ hid e f
    exact h.trans (by change E*t*_ ≤ _; gcongr; linarith)

end SigmaModel.Tools.EdgeSide
