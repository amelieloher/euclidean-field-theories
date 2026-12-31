module

public import SigmaModel.Proofs.Grad.PositiveForms.LocalEstimate
public import SigmaModel.Proofs.Grad.PositiveForms.Spatial
public import SigmaModel.Proofs.Grad.PositiveForms.Predicted
public import SigmaModel.Proofs.Grad.PositiveForms.Response

/-!
# Assembly of local input estimates for GradVelocityPositiveForms
P2:L3417–3434. The slow rate controls the errors and the fixed rate
controls the leading terms.
-/

public section

open MeasureTheory

namespace SigmaModel.GradVelocityPositiveForms

open Compact Stiff Grad Bg GradVelocityCost

variable {g : Grid} {d : ℕ}

@[expose] noncomputable def chordAverage (r : ℝ) (V : Config g.Y (d+1)) (x : g.X) : ℝ :=
  edgeAverage r (ambientConfig V) (g.index x)

@[expose] noncomputable def starCoefficient (a B S Cstar : ℝ) : ℝ :=
  1 + 2 * B * Real.exp (3*a) * S * (3*Cstar+8)

@[expose] noncomputable def localCoefficient (a B S η α N Sη Cpath Ccoord Cresp A : ℝ) : ℝ :=
  1 + A + Ccoord * Real.exp (3*α) + 2 * B * S * Real.exp (a/2) +
    B * S * Real.exp (a/2) * (2*Cpath+6) +
    Cresp * Real.exp (α+η) * Real.sqrt N * (1 + Real.exp (5*α)) * Sη * (2*Cpath+6)

structure SpatialRates (a α β η : ℝ) : Prop where
  alpha : 0 < α
  beta : α ≤ β
  star : 10 * β ≤ a / 2
  lift : 10 * α ≤ η

structure CoarsePathBound (r C : ℝ) (V : Config g.Y (d+1)) (w : g.Y → Amb (d+1)) : Prop where
  large : 1 ≤ C
  small : ∀ x, chordAverage r V x ≤ 1
  difference : ∀ x Y, ‖w Y - w (g.index x)‖ ^ 2 -
    inner ℝ (w (g.index x)) ((V Y : Amb (d+1)) - V (g.index x)) ^ 2 ≤
      C * Real.exp (9 * r * siteDist (g.index x) Y) *
        (gradB r V w x ^ 2 + chordAverage r V x ^ 3 * ‖w (g.index x)‖ ^ 2)

theorem anchor_estimates {D : ConditionalData g d} {V : Config g.Y (d+1)} {E : Frame d g.X}
    {w : g.Y → Amb (d+1)} {v : EuclidCoords g.X d → g.X → Amb (d+1)}
    {μ : Measure (EuclidCoords g.X d)} [IsProbabilityMeasure μ]
    {a B S α β η Sη N Cpath Cstar Ccoord Cresp noise : ℝ}
    (hrates : SpatialRates a α β η) (hB : 0 ≤ B) (hS : 0 ≤ S) (hSη : 0 ≤ Sη)
    (hCc : 0 ≤ Ccoord) (hCr : 0 ≤ Cresp) (hn : 0 ≤ noise)
    (hsum : ∀ X : g.Y, ∑ Y : g.Y, Real.exp (-(a/2) * siteDist X Y) ≤ S)
    (hsumη : ∀ X : g.Y, ∑ Y : g.Y, Real.exp (-(η/2) * siteDist X Y) ≤ Sη)
    (hN : 0 ≤ N)
    (hdeg : ∀ X : g.Y, ((Finset.univ.filter fun Y => siteDist X Y = 1).card : ℝ) ≤ N)
    (hg : g.Legal) (hP : g.PredictionBound D.φ D.incoming.K a B)
    (hrow : ∀ x, ∑ Y, g.P D.φ D.incoming.K x Y = 1)
    (hp : ∀ x, 3/4 ≤ ‖g.predict D.φ D.incoming.K V x‖)
    (hw : Tangent V w) (hc : CoarsePathBound α Cpath V w) (hcs : CoarsePathBound β Cstar V w)
    (hspin : ∀ x, MomentBound μ 5 (fun z => D.q V E z x - D.pred V x)
      (Ccoord * (chordAverage α V x ^ 3 + noise)))
    (hresp : ∀ x, MomentBound μ 4 (fun z => v z x - meanGenerator D V w x (D.q V E z x))
      (Cresp * (noise + chordAverage η V x) * edgeAverage η (generator V w) (g.index x))) :
    let A := starCoefficient a B S Cstar
    let C := localCoefficient a B S η α N Sη Cpath Ccoord Cresp A
    ∀ x, AnchorBounds μ (D.q V E) v (D.pred V) (meanGenerator D V w)
      x (V (g.index x)) (w (g.index x)) C (chordAverage α V x) noise (gradB α V w x)
      (A / g.L * gradB β V w x) (A / g.L * chordAverage β V x) := by
  dsimp only
  intro x
  let A := starCoefficient a B S Cstar
  let C := localCoefficient a B S η α N Sη Cpath Ccoord Cresp A
  let t := chordAverage α V x
  let ts := chordAverage β V x
  let b := gradB α V w x
  let bs := gradB β V w x
  let e := V (g.index x)
  let u := w (g.index x)
  let l := noise + t
  let U := b + l * ‖u‖
  have hα := hrates.alpha
  have hβ : 0 < β := hα.trans_le hrates.beta
  have ha : 0 < a := by linarith [hrates.star]
  have hη : 0 < η := by linarith [hrates.lift]
  have hL : (1 : ℝ) ≤ g.L := by
    exact_mod_cast (by have := hg.2.1; omega : 1 ≤ g.L)
  have hL' : (0 : ℝ) < g.L := by linarith
  have hcc := hc.large
  have hccs := hcs.large
  have hA₁ : 1 ≤ A := by
    dsimp [A, starCoefficient]
    exact le_add_of_nonneg_right (by positivity)
  have hA : 0 ≤ A := by linarith
  have hC₁ : A ≤ C := by
    dsimp [C, localCoefficient]
    have h1 : 0 ≤ Ccoord * Real.exp (3*α) := by positivity
    have h2 : 0 ≤ 2 * B * S * Real.exp (a/2) := by positivity
    have h3 : 0 ≤ B * S * Real.exp (a/2) * (2*Cpath+6) := by positivity
    have h4 : 0 ≤ Cresp * Real.exp (α+η) * Real.sqrt N * (1+Real.exp (5*α)) * Sη *
        (2*Cpath+6) := by positivity
    linarith
  have ht : 0 ≤ t := edgeAverage_nonneg _ _ _
  have hts : 0 ≤ ts := edgeAverage_nonneg _ _ _
  have hl : 0 ≤ l := add_nonneg hn ht
  have hU : 0 ≤ U := add_nonneg (gradB_nonneg _ _ _ _) (mul_nonneg hl (norm_nonneg _))
  have hU' : 0 ≤ b + t * ‖u‖ := add_nonneg (gradB_nonneg _ _ _ _) (by positivity)
  have hw0 (s : g.X) (hs : siteDist x s ≤ 1) : siteDist (g.index x) (g.index s) ≤ 1 :=
    (CompactMargins.index_dist g hg x s).trans hs
  have hshift (r : ℝ) (hr : 0 ≤ r) (F : g.Y → ℝ) (hF : ∀ Y, 0 ≤ F Y)
      (s : g.X) (hs : siteDist x s ≤ 1) :
      (∑ Y, Real.exp (-r * siteDist (g.index s) Y) * F Y) ≤
        Real.exp r * (∑ Y, Real.exp (-r * siteDist (g.index x) Y) * F Y) := by
    refine (average_change hr F hF _ _).trans (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr ?_)
      (Finset.sum_nonneg (fun Y _ => mul_nonneg (Real.exp_nonneg _) (hF Y))))
    have hh : (siteDist (g.index x) (g.index s) : ℝ) ≤ 1 := by exact_mod_cast hw0 s hs
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hh hr
  have hshiftT (s : g.X) (hs : siteDist x s ≤ 1) :
      chordAverage α V s ≤ Real.exp α * t :=
    hshift α hα.le (edgeVariation (ambientConfig V)) (edgeVariation_nonneg _) s hs
  have hts' : ts ≤ t :=
    average_rate hrates.beta (edgeVariation (ambientConfig V)) (edgeVariation_nonneg _) _
  have hexp {r : ℝ} (hr : r ≤ a/2) {K : ℝ} (hK : 0 ≤ K) (Y : g.Y) :
      Real.exp (r * siteDist (g.index x) Y) * K ≤
        Real.exp ((a/2) * siteDist (g.index x) Y) * K :=
    mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg _))) hK
  have hchord {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ a/2) (Y : g.Y) :
      ‖(V Y : Amb (d+1)) - e‖ ≤ Real.exp ((a/2) * siteDist (g.index x) Y) * chordAverage r V x :=
    (norm_sub_le_edgeAverage hr (ambientConfig V) _ Y).trans
      (hexp hr' (edgeAverage_nonneg _ _ _) Y)
  have hslow := coarse_field_estimates hα hcc V w hw x (hc.small x) (hc.difference x)
  have hstar := coarse_field_estimates hβ hccs V w hw x (hcs.small x) (hcs.difference x)
  have hsU : b + t * ‖u‖ ≤ U := by
    dsimp [U, l]
    nlinarith only [mul_nonneg hn (norm_nonneg u)]
  have hslow' (Y : g.Y) : ‖generator V w Y - generator V w (g.index x)‖ ≤
      Real.exp (5*α * siteDist (g.index x) Y) * ((2*Cpath+6) * U) :=
    (hslow Y).1.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hsU (by linarith)) (Real.exp_nonneg _))
  have hCparts :
      Ccoord * Real.exp (3*α) ≤ C ∧ 2*B*S*Real.exp (a/2) ≤ C ∧
      B*S*Real.exp (a/2)*(2*Cpath+6) ≤ C ∧
      Cresp * Real.exp (α+η) * Real.sqrt N * (1 + Real.exp (5*α)) * Sη * (2*Cpath+6) ≤ C := by
    have h₁ : 0 ≤ Ccoord * Real.exp (3*α) := by positivity
    have h₂ : 0 ≤ 2*B*S*Real.exp (a/2) := by positivity
    have h₃ : 0 ≤ B*S*Real.exp (a/2)*(2*Cpath+6) := by positivity
    have h₄ : 0 ≤ Cresp * Real.exp (α+η) * Real.sqrt N * (1 + Real.exp (5*α)) * Sη *
        (2*Cpath+6) := by positivity
    dsimp [C, localCoefficient]
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s hs
    refine (hspin s).mono ?_
    have h₁ := pow_le_pow_left₀ (edgeAverage_nonneg _ _ _) (hshiftT s hs) 3
    rw [mul_pow, ← Real.exp_nat_mul] at h₁
    norm_num at h₁
    have h₂ : 1 ≤ Real.exp (3*α) := Real.one_le_exp (by positivity)
    have he := mul_le_mul_of_nonneg_left (add_le_add h₁ (le_mul_of_one_le_left hn h₂)) hCc
    exact he.trans (by
      have hh := mul_le_mul_of_nonneg_right hCparts.1 (show 0 ≤ t^3+noise by positivity)
      nlinarith only [hh])
  · intro s hs
    exact (predicted_anchor ha hB hsum hP hrow hp (hw0 s hs) ht
      (hchord hα.le (by linarith [hrates.star, hrates.beta]))).trans
        (mul_le_mul_of_nonneg_right hCparts.2.1 ht)
  · intro s hs
    have hh := predicted_rotation_anchor ha hB hsum hP hrow w (hw0 s hs)
      (show 0 ≤ (2*Cpath+6) * U by positivity) (fun Y =>
        (hslow' Y).trans (hexp (by linarith [hrates.star, hrates.beta]) (by positivity) Y))
    exact hh.trans (by
      have hh' := mul_le_mul_of_nonneg_right hCparts.2.2.1 hU
      nlinarith only [hh'])
  · intro s hs
    have h₁ := average_rate (show α ≤ η by linarith [hrates.lift])
      (edgeVariation (ambientConfig V)) (edgeVariation_nonneg _) (g.index s)
    have h₂ : noise + chordAverage η V s ≤ Real.exp α * l := by
      change chordAverage η V s ≤ chordAverage α V s at h₁
      have hh := (h₁.trans (hshiftT s hs))
      have hn' := le_mul_of_one_le_left hn (Real.one_le_exp hα.le)
      dsimp [l]
      nlinarith only [hh, hn']
    have h₃ := coarse_generator_average (by positivity : 0 ≤ 5*α)
      (by linarith [hrates.lift] : 5*α ≤ η/2) hN hdeg hsumη V w x
      (show 0 ≤ (2*Cpath+6) * U by positivity) hslow'
    have h₄ := (hshift η hη.le (edgeVariation (generator V w)) (edgeVariation_nonneg _) s hs).trans
      (mul_le_mul_of_nonneg_left h₃ (Real.exp_nonneg _))
    refine (hresp s).mono ?_
    have h₅ := mul_le_mul h₂ h₄ (edgeAverage_nonneg _ _ _) (by positivity)
    have h₆ := mul_le_mul_of_nonneg_left h₅ hCr
    have h₇ := mul_le_mul_of_nonneg_right hCparts.2.2.2 (show 0 ≤ l * U by positivity)
    change Cresp * (noise + chordAverage η V s) * edgeAverage η (generator V w) (g.index s)
      ≤ C * l * U
    calc
      _ ≤ (Cresp * (Real.exp α * Real.exp η) * Real.sqrt N * (1 + Real.exp (5 * α)) *
          Sη * (2 * Cpath + 6)) * (l * U) := by
        simpa only [edgeAverage, mul_assoc, mul_comm, mul_left_comm] using h₆
      _ ≤ _ := by
        rw [Real.exp_add] at h₇
        simpa only [mul_assoc] using h₇
  · intro y hy
    have hZ : 0 ≤ (3*Cstar+8) * (bs + ts * Real.sqrt ts * ‖u‖) := by
      have hb := gradB_nonneg β V w x
      positivity
    have hh := predicted_rotation_chord ha hB hsum hg hP hrow w hy hZ
      (fun Y => (hstar Y).2.trans (hexp hrates.star hZ Y))
    have hcoef : B * Real.exp (3*a) * S * (3*Cstar+8) ≤ A := by
      dsimp [A, starCoefficient]
      have hh' : 0 ≤ B * Real.exp (3*a) * S * (3*Cstar+8) := by positivity
      linarith
    have hAdiv : A / g.L ≤ C :=
      ((div_le_iff₀ hL').mpr (le_mul_of_one_le_right hA hL)).trans hC₁
    have hb' := gradB_nonneg β V w x
    have hTS : ts * Real.sqrt ts * ‖u‖ ≤ t * Real.sqrt t * ‖u‖ := by
      gcongr
    refine hh.trans ?_
    have h₁ := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hcoef hL'.le)
      (show 0 ≤ bs + ts * Real.sqrt ts * ‖u‖ by positivity)
    have h₂ := mul_le_mul hAdiv hTS (by positivity) (by linarith)
    change _ ≤ A / g.L * bs + C * t * Real.sqrt t * ‖u‖
    calc
      _ ≤ A / g.L * (bs + ts * Real.sqrt ts * ‖u‖) := by
        convert h₁ using 1; ring
      _ = A / g.L * bs + A / g.L * (ts * Real.sqrt ts * ‖u‖) := by ring
      _ ≤ _ := by simpa only [mul_assoc] using add_le_add (le_refl (A / g.L * bs)) h₂
  · intro y hy
    refine (predicted_chord ha hB hsum hg hP hrow hp hy hts
      (hchord hβ.le (by linarith [hrates.star]))).trans ?_
    apply mul_le_mul_of_nonneg_right _ hts
    apply div_le_div_of_nonneg_right _ hL'.le
    dsimp [A, starCoefficient]
    have hh : 0 ≤ (2 * B * Real.exp (3*a) * S) * (3*Cstar+7) := by positivity
    nlinarith only [hh]

end SigmaModel.GradVelocityPositiveForms
