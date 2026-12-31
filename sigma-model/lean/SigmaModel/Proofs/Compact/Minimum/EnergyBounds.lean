module

public import SigmaModel.Proofs.Compact.Minimum.UniformReadouts

/-!
# Through fourth derivatives of the parameterized conditional energy,
P2:L1053. The chain rule retains diameter decay uniformly in the grid size.
-/

public section

open scoped ENat

namespace SigmaModel.CompactMinimumTools

open Compact

noncomputable section

theorem diameter_pair_le {R m : ℕ} (I : Fin m → Site R R) (i j : Fin m) :
    siteDist (I i) (I j) ≤ diameter I := by
  unfold diameter
  exact (le_ciSup (f := fun j => siteDist (I i) (I j)) (Finite.bddAbove_range _) j).trans
    (le_ciSup (f := fun i => ⨆ j, siteDist (I i) (I j)) (Finite.bddAbove_range _) i)

theorem energy_outer_bound {n : ℕ} (g : Grid) (U : Config g.X n → ℝ)
    (q : Config g.X n) {τ C rate a : ℝ} (hq : q ∈ chart τ)
    (hU : IsRegularEnergy τ C rate U) (hC : 0 ≤ C) (ha : 0 ≤ a) (har : a ≤ rate)
    (hdist : ∀ x y, siteDist (g.index x) (g.index y) ≤ siteDist x y)
    (k : ℕ) (hk : 0 < k) (hk4 : k ≤ 4) (i j : Fin k) (s : Fin k → g.X)
    (w : Fin k → Amb n) :
    ‖iteratedFDeriv ℝ k (normalizedExtension U) (fun x => (q x : Amb n))
        (fun b => Pi.single (s b) (w b))‖ ≤
      C * Real.exp (-a * siteDist (g.index (s i)) (g.index (s j))) * ∏ b, ‖w b‖ := by
  apply site_multilinear_bound _ s (by positivity : 0 ≤ C * Real.exp _) _ w
  intro v hv
  rw [Real.norm_eq_abs]
  apply (hU.2.2.1 q hq k hk hk4 s v hv).trans
  apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) hC
  have hd : (siteDist (g.index (s i)) (g.index (s j)) : ℝ) ≤ diameter s :=
    by exact_mod_cast (hdist _ _).trans (diameter_pair_le s i j)
  have h₁ := mul_le_mul_of_nonneg_left hd ha
  have h₂ := mul_le_mul_of_nonneg_right har (Nat.cast_nonneg (α := ℝ) (diameter s))
  linarith

theorem regular_composition_bound {n L : ℕ} (hn : 1 ≤ n)
    (g : Grid) (φ : ℝ → ℝ) (I : Incoming g n) (u : JointArray g n)
    (q : Config g.X n) (hq : graphRead g φ I.K u = fun x => (q x : Amb n))
    {τ C rate a B : ℝ} (hchart : q ∈ chart τ) (hU : IsRegularEnergy τ C rate I.U)
    (ha : 0 < a) (har : a ≤ rate) (hC : 0 ≤ C) (hB : 1 ≤ B)
    (hblock : ∀ Y, (g.block Y).card ≤ (L + 1) ^ 2)
    (hdist : ∀ x y, siteDist (g.index x) (g.index y) ≤ siteDist x y)
    (hp : ∀ Y, ambientArray u.2 Y ≠ 0)
    (hpred : ∀ x, predicted g φ I.K u.2 x ≠ 0)
    (hz : ∀ x, ‖tangentPart g φ I.K u x‖ < 1)
    (hgraph : ∀ k : ℕ, 0 < k → k ≤ 4 → ∀ J : Fin k → JointLabels g n, ∀ j x,
      ‖iteratedFDeriv ℝ k (fun u => graphRead g φ I.K u x) u
        (implicitDirection ∘ J)‖ ≤ B *
          Real.exp (-a * siteDist (g.index x) (jointLabel g (J j))))
    (k : ℕ) (hk : 0 < k) (hk4 : k ≤ 4) (J : Fin k → JointLabels g n) (i j : Fin k) :
    ‖iteratedFDeriv ℝ k (fun u => normalizedExtension I.U (graphRead g φ I.K u)) u
      (implicitDirection ∘ J)‖ ≤ partitionBudget * C * B ^ 4 * (massBound n L (a / 16)) ^ 4 *
        Real.exp (-(a / 16) * siteDist (jointLabel g (J i)) (jointLabel g (J j))) := by
  let _ := siteMetric g.coarse
  let N := massBound n L (a / 16)
  have hN : 1 ≤ N := massBound_ge_one n L (by positivity)
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hk4' : (k : ℝ) ≤ 4 := by exact_mod_cast hk4
  have hrate : a / 16 ≤ a / (4 * k) := by
    apply div_le_div_of_nonneg_left ha.le (by positivity)
    linarith
  have hsum (Y : g.Y) : ∑ x : g.X,
      Real.exp (-(a / (4 * k)) * siteDist (g.index x) Y) ≤ N := by
    apply (Finset.sum_le_sum (fun x _ => Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg hrate) (by positivity)))).trans
    exact fine_site_massBound g hn hblock (by positivity) Y
  have hqs : graphRead g φ I.K u ∈ ambientChart (chart τ) := by
    rw [hq]
    exact chart_ambient_coe _ hchart
  have hUs := ((hU.1 _ hqs).contDiffAt
    ((isOpen_ambientChart (isOpen_chart τ)).mem_nhds hqs)).of_le
      (by simp : (k : WithTop ℕ∞) ≤ (⊤ : ℕ∞))
  have hgs : ContDiffAt ℝ k (graphRead g φ I.K) u := contDiffAt_pi.mpr
    fun x => (graphRead_smooth g φ I.K u hp x (hpred x) (hz x)).of_le (by simp)
  have h := composition_decay hk g.index (jointLabel g ∘ J) u (normalizedExtension I.U)
    (graphRead g φ I.K) (implicitDirection ∘ J) hUs hgs ha hB hC hN hsum
    (fun m hm hmk s t K v => by
      change ‖iteratedFDeriv ℝ m (normalizedExtension I.U) (graphRead g φ I.K u)
        (fun b => Pi.single (K b) (v b))‖ ≤ C * Real.exp (-a *
          siteDist (g.index (K s)) (g.index (K t))) * ∏ b, ‖v b‖
      rw [hq]
      exact energy_outer_bound g I.U q hchart hU hC ha.le har hdist m hm (hmk.trans hk4) s t K v)
    (fun m hm hmk K x t => by
      have h := (ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : g.X => Amb n) x).iteratedFDeriv_comp_left
        hgs (i := m) (by exact_mod_cast hmk)
      have he := congrArg (fun M => M ((implicitDirection ∘ J) ∘ K)) h
      change iteratedFDeriv ℝ m (fun u => graphRead g φ I.K u x) u
        ((implicitDirection ∘ J) ∘ K) = iteratedFDeriv ℝ m (graphRead g φ I.K) u
          ((implicitDirection ∘ J) ∘ K) x at he
      rw [← he]
      exact hgraph m hm (hmk.trans hk4) (J ∘ K) t x) i j
  have hb0 : 0 ≤ B := by linarith
  have hn0 : 0 ≤ N := by linarith
  have hbudget0 : 0 ≤ partitionBudget := by linarith [partitionBudget_ge_one]
  apply h.trans
  apply mul_le_mul
  · exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right (partitionBudget_le k hk4) hC)
      (pow_le_pow_right₀ hB hk4) (by positivity) (by positivity))
      (pow_le_pow_right₀ hN hk4) (by positivity) (by positivity)
  · exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hrate) (by positivity))
  · positivity
  · positivity

theorem uniform_joint_bounds (n L : ℕ) (hn : 1 ≤ n) (cstar Cstar C rate : ℝ)
    (hcstar : 0 < cstar) (hCstar : 0 < Cstar) (hC : 0 < C) (hrate : 0 < rate) :
    ∃ B D η : ℝ, 1 ≤ B ∧ 0 < D ∧ 0 < η ∧
      ∀ (g : Grid) (φ : ℝ → ℝ) (I : Incoming g n) (b τ : ℝ) (u : JointArray g n)
        (q : Config g.X n),
        1 ≤ b → IsRegularEnergy τ C rate I.U →
        g.PredictionBound φ I.K cstar Cstar →
        (∀ Y, (g.block Y).card ≤ (L + 1) ^ 2) →
        (∀ Y x, 0 ≤ g.Q φ Y x ∧ g.Q φ Y x ≤ 1) →
        (∀ x y, siteDist (g.index x) (g.index y) ≤ siteDist x y) →
        (∀ Y, 1 / 2 ≤ ‖ambientArray u.2 Y‖ ∧ ‖ambientArray u.2 Y‖ ≤ 2) →
        (∀ x, ‖ambientArray u.1 x‖ ≤ 1 / 4) →
        (∀ x, 1 / 2 ≤ ‖predicted g φ I.K u.2 x‖) →
        (∀ Y, 1 / 2 ≤ ‖blockRead g φ I.K u Y‖ ∧ ‖blockRead g φ I.K u Y‖ ≤ 1) →
        graphRead g φ I.K u = (fun x => (q x : Amb n)) → q ∈ chart τ →
        (∀ k : ℕ, 0 < k → k ≤ 4 → ∀ J : Fin k → JointLabels g n, ∀ j x,
          ‖iteratedFDeriv ℝ k (fun u => graphRead g φ I.K u x) u
            (implicitDirection ∘ J)‖ ≤ B *
              Real.exp (-η * siteDist (g.index x) (jointLabel g (J j)))) ∧
        ∀ k : ℕ, 0 < k → k ≤ 4 → ∀ J : Fin k → JointLabels g n, ∀ i j,
          ‖iteratedFDeriv ℝ k (jointEnergy g φ I.K I.U b) u (implicitDirection ∘ J)‖ ≤
            D * Real.exp (-η * siteDist (jointLabel g (J i)) (jointLabel g (J j))) := by
  obtain ⟨B, hB, hread⟩ := uniform_readouts n L hn cstar Cstar hcstar hCstar
  let a := min (cstar / 4) rate
  have ha : 0 < a := lt_min (by positivity) hrate
  let N := massBound n L (a / 16)
  let Ns := massBound n L (a / 4)
  have hN : 1 ≤ N := massBound_ge_one n L (by positivity)
  have hNs : 1 ≤ Ns := massBound_ge_one n L (by positivity)
  let D₀ := partitionBudget * C * B ^ 4 * N ^ 4
  have hD : 0 < D₀ := by
    have := partitionBudget_ge_one
    positivity
  refine ⟨B, D₀ + 3 * (B * Ns), a / 16, hB, by positivity, by positivity, ?_⟩
  intro g φ I b τ u q hb hU hP hblock hQ hdist hp hz hpred hm hq hchart
  have hp' (Y : g.Y) : ambientArray u.2 Y ≠ 0 := by
    intro he
    have h := (hp Y).1
    norm_num [he] at h
  have hpred' (x : g.X) : predicted g φ I.K u.2 x ≠ 0 := by
    intro he
    have h := hpred x
    norm_num [he] at h
  have hm' (Y : g.Y) : blockRead g φ I.K u Y ≠ 0 := by
    intro he
    have h := (hm Y).1
    norm_num [he] at h
  have htan (x : g.X) : ‖tangentPart g φ I.K u x‖ < 1 :=
    (localTangent_small (pole g φ I.K u.2 x, ambientArray u.1 x)
      (by rw [pole, hat_norm (hpred' x)]) (hz x)).trans_lt (by norm_num)
  have h := hread g φ I.K b u hb hP hblock hQ hp hz hpred hm
  have hrate₁ (d : ℕ) : Real.exp (-(cstar / 4) * d) ≤ Real.exp (-a * d) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _)) (by positivity))
  have hrate₂ (d : ℕ) : Real.exp (-(a / 4) * d) ≤ Real.exp (-(a / 16) * d) :=
    Real.exp_le_exp.mpr (by nlinarith [mul_nonneg ha.le (Nat.cast_nonneg (α := ℝ) d)])
  have hrate₃ (d : ℕ) : Real.exp (-a * d) ≤ Real.exp (-(a / 16) * d) :=
    Real.exp_le_exp.mpr (by nlinarith [mul_nonneg ha.le (Nat.cast_nonneg (α := ℝ) d)])
  have hgraph (k : ℕ) (hk : 0 < k) (hk4 : k ≤ 4) (J : Fin k → JointLabels g n)
      (j : Fin k) (x : g.X) :=
    ((h k hk hk4 J j).1 x).trans (mul_le_mul_of_nonneg_left (hrate₁ _) (by linarith : 0 ≤ B))
  refine ⟨fun k hk hk4 J j x => (hgraph k hk hk4 J j x).trans
    (mul_le_mul_of_nonneg_left (hrate₃ _) (by linarith)), ?_⟩
  intro k hk hk4 J i j
  let _ := siteMetric g.coarse
  let d := implicitDirection ∘ J
  let x := jointLabel g (J i)
  let y := jointLabel g (J j)
  let f := fun u => normalizedExtension I.U (graphRead g φ I.K u)
  let o := fun u : JointArray g n => ∑ Y, observationTerm g φ I.K u Y
  let l := fun u : JointArray g n => ∑ x, areaTerm g φ I.K b u x
  let t := fun u : JointArray g n => ∑ x, normalTerm g φ I.K u x
  let e := Real.exp (-(a / 16) * siteDist x y)
  have hf : ‖iteratedFDeriv ℝ k f u d‖ ≤ D₀ * e :=
    regular_composition_bound hn g φ I u q hq hchart hU ha (min_le_right _ _) hC.le hB
      hblock hdist hp' hpred' htan hgraph k hk hk4 J i j
  have hmass (Y : g.Y) : ∑ z : g.X, Real.exp (-(a / 4) * siteDist (g.index z) Y) ≤ Ns :=
    fine_site_massBound g hn hblock (by positivity) Y
  have hmass' (Y : g.Y) : ∑ Z : g.Y, Real.exp (-(a / 4) * siteDist Z Y) ≤ Ns := by
    simp only [Bg.PathGeometry.dist_comm _ Y]
    exact coarse_site_massBound g hn (by positivity) Y
  have ho : ‖iteratedFDeriv ℝ k o u d‖ ≤ B * Ns * e := by
    apply (local_sum_deriv x y (id : g.Y → g.Y) (fun Y u => observationTerm g φ I.K u Y)
      u k d ha.le (by linarith : 0 ≤ B)
      (fun Y => (observationTerm_smooth g φ I.K u hp' hpred' htan Y (hm' Y)).of_le (by simp))
      (fun Y => ((h k hk hk4 J i).2.2.2 Y).trans
        (mul_le_mul_of_nonneg_left (hrate₁ _) (by linarith)))
      (fun Y => ((h k hk hk4 J j).2.2.2 Y).trans
        (mul_le_mul_of_nonneg_left (hrate₁ _) (by linarith)))
      (hmass' x)).trans
    exact mul_le_mul_of_nonneg_left (hrate₂ _) (by positivity)
  have hl : ‖iteratedFDeriv ℝ k l u d‖ ≤ B * Ns * e := by
    apply (local_sum_deriv x y g.index (fun z u => areaTerm g φ I.K b u z)
      u k d ha.le (by linarith : 0 ≤ B)
      (fun z => (areaTerm_smooth g φ I.K b u hp' z (hpred' z) (htan z)).of_le (by simp))
      (fun z => ((h k hk hk4 J i).2.1 z).trans
        (mul_le_mul_of_nonneg_left (hrate₁ _) (by linarith)))
      (fun z => ((h k hk hk4 J j).2.1 z).trans
        (mul_le_mul_of_nonneg_left (hrate₁ _) (by linarith))) (hmass x)).trans
    exact mul_le_mul_of_nonneg_left (hrate₂ _) (by positivity)
  have ht : ‖iteratedFDeriv ℝ k t u d‖ ≤ B * Ns * e := by
    apply (local_sum_deriv x y g.index (fun z u => normalTerm g φ I.K u z)
      u k d ha.le (by linarith : 0 ≤ B)
      (fun z => (normalTerm_smooth g φ I.K u hp' z (hpred' z)).of_le (by simp))
      (fun z => ((h k hk hk4 J i).2.2.1 z).trans
        (mul_le_mul_of_nonneg_left (hrate₁ _) (by linarith)))
      (fun z => ((h k hk hk4 J j).2.2.1 z).trans
        (mul_le_mul_of_nonneg_left (hrate₁ _) (by linarith))) (hmass x)).trans
    exact mul_le_mul_of_nonneg_left (hrate₂ _) (by positivity)
  have hq' : graphRead g φ I.K u ∈ ambientChart (chart τ) := by
    rw [hq]
    exact chart_ambient_coe _ hchart
  have hfs : ContDiffAt ℝ k f u :=
    (((hU.1 _ hq').contDiffAt ((isOpen_ambientChart (isOpen_chart τ)).mem_nhds hq')).comp u
      (contDiffAt_pi.mpr fun x => graphRead_smooth g φ I.K u hp' x (hpred' x) (htan x))).of_le
      (by simp)
  have hos : ContDiffAt ℝ k o u := ContDiffAt.sum fun Y _ =>
    (observationTerm_smooth g φ I.K u hp' hpred' htan Y (hm' Y)).of_le (by simp)
  have hls : ContDiffAt ℝ k l u := ContDiffAt.sum fun x _ =>
    (areaTerm_smooth g φ I.K b u hp' x (hpred' x) (htan x)).of_le (by simp)
  have hts : ContDiffAt ℝ k t u := ContDiffAt.sum fun x _ =>
    (normalTerm_smooth g φ I.K u hp' x (hpred' x)).of_le (by simp)
  change ‖iteratedFDeriv ℝ k (f + o + l + t) u d‖ ≤ _
  rw [iteratedFDeriv_add_apply (f := f + o + l) (g := t) ((hfs.add hos).add hls) hts,
    iteratedFDeriv_add_apply (f := f + o) (g := l) (hfs.add hos) hls,
    iteratedFDeriv_add_apply (f := f) (g := o) hfs hos]
  simp only [add_apply]
  calc
    _ ≤ ‖iteratedFDeriv ℝ k f u d‖ + ‖iteratedFDeriv ℝ k o u d‖ +
          ‖iteratedFDeriv ℝ k l u d‖ + ‖iteratedFDeriv ℝ k t u d‖ :=
      (norm_add_le _ _).trans (add_le_add_left
        ((norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)) _)
    _ ≤ D₀ * e + B * Ns * e + B * Ns * e + B * Ns * e := by
      exact add_le_add (add_le_add (add_le_add hf ho) hl) ht
    _ = _ := by dsimp [e]; ring


end

end SigmaModel.CompactMinimumTools

