module

public import SigmaModel.Proofs.Del.RefinementEstimates.Budgets
public import SigmaModel.Proofs.Del.RefinementEstimates.WindowPropagation
import SigmaModel.Proofs.Del.RefinementEstimates.Step
import SigmaModel.Proofs.Del.RefinementEstimates.Parent
import SigmaModel.Proofs.Del.PairedReverse.Tools

/-!
# DelRefinementEstimates: refinement on actual sample towers
The tracked-field version of P2:L4432–4443, with a nested buffer as in P2:L4467.
-/

public section

namespace SigmaModel.DelRefinementEstimates

open Compact Stiff Del
open scoped Matrix

/-- The level at depth j below the chosen coarse sample. -/
abbrev depthLevel {J : ℕ} (i : Fin (J+1)) (j : ℕ) : Fin (J+1) :=
  ⟨i.val-j, by have := i.isLt; omega⟩

/-- At nonzero depth, the observation whose fine endpoint is at that depth. -/
abbrev depthStep {J : ℕ} (i : Fin (J+1)) (j : ℕ) (hi : 0 < i.val) : Fin J :=
  ⟨i.val-(j+1), by have := i.isLt; omega⟩

/-- Lattice radius at depth j, with a fixed amount of physical room removed at each step. -/
@[expose] def windowRadius (L k s m j : ℕ) : ℕ :=
  L^j*(s+(k-j)*(2*m+2))

theorem radius_buffer {L : ℕ} (hL : 1 ≤ L) (k s m j : ℕ) (hj : j < k) :
    m ≤ windowRadius L k s m j ∧
      windowRadius L k s m (j+1)+m+1 ≤ L*(windowRadius L k s m j-m) := by
  let p := L^j
  have hp : 1 ≤ p := one_le_pow₀ hL
  have hk : k-j = k-(j+1)+1 := by omega
  have radix : windowRadius L k s m j =
      p*(s+(k-(j+1))*(2*m+2)) + p*(2*m+2) := by
    unfold windowRadius
    rw [hk]
    ring
  have hm : m ≤ p*(2*m+2) :=
    (show m ≤ 2*m+2 by omega).trans (Nat.le_mul_of_pos_left _ (by omega : 0 < p))
  refine ⟨by omega, ?_⟩
  have h' : m+1+L*m ≤ L*(p*(2*m+2)) := by
    calc
      _ ≤ L*(2*m+2) := by
        have hh := Nat.le_mul_of_pos_left (m+1) (by omega : 0 < L)
        nlinarith
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by omega : 0 < p))
  have hnext : windowRadius L k s m (j+1) = L*(p*(s+(k-(j+1))*(2*m+2))) := by
    unfold windowRadius
    rw [pow_succ', mul_assoc]
  rw [hnext, radix, Nat.mul_sub_left_distrib]
  apply Nat.le_sub_of_add_le
  calc
    _ ≤ L*(p*(s+(k-(j+1))*(2*m+2))) + L*(p*(2*m+2)) := by omega
    _ = _ := (Nat.mul_add _ _ _).symm

theorem radius_le_max {L : ℕ} (hL : 1 ≤ L) (k s m j : ℕ) (hj : j ≤ k) :
    windowRadius L k s m j ≤ L^k*(s+k*(2*m+2)) :=
  Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) hj)
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) _)

private theorem initial_residual {R n : ℕ} [NeZero R]
    {K : Matrix (Site R R) (Site R R) ℝ} {rate row : ℝ}
    (ha : 0 < rate) (hrow : 0 ≤ row)
    (hK : ∀ x y, |K x y| ≤ row*Real.exp (-rate*siteDist x y))
    (u : Config (Site R R) n) (x : Site R R) (j : Fin n) :
    |(K *ᵥ fun y => (u y : Amb n) j) x| ≤ row*CompactMargins.expMass rate := by
  simp only [Matrix.mulVec, dotProduct]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simp only [abs_mul]
  calc
    _ ≤ ∑ y, row*Real.exp (-rate*siteDist x y) := by
      refine Finset.sum_le_sum fun y _ => ?_
      have hu : |(u y : Amb n) j| ≤ 1 :=
        (PiLp.norm_apply_le (u y : Amb n) j).trans_eq
          (by simpa only [dist_zero_right] using Metric.mem_sphere.mp (u y).property)
      exact (mul_le_of_le_one_right (abs_nonneg _) hu).trans (hK x y)
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (CompactMargins.site_exp_sum ha x) hrow

private theorem output_chords {L : ℕ} {r : Rules 3 L} (hr : r.Valid)
    {R : ℕ} [NeZero R] (q : Config (Site R R) 3)
    (hq : Ecut r.t.rate q < 8*r.t.T) :
    q ∈ chart (4*r.t.τ) ∧ ∀ e, chord q e ≤ r.τzero := by
  obtain ⟨hτ, hsmall, hT⟩ :
      0 < r.τzero ∧ r.τzero < r.t.τ/8 ∧ 8*r.t.T ≤ r.τzero^Compact.p := by
    unfold Rules.Valid at hr
    tauto
  have h := chord_le_margin hτ.le hT hq
  exact ⟨fun e => (h e).trans_lt (by linarith), h⟩

variable {L : ℕ} {r : Rules 3 L} {H β : ℝ} {R : ℕ} {hs : (r.schedule H β R).Valid}

/-- Coordinate of the scalar Hessian applied to a spin field at one level. -/
@[expose] noncomputable def levelResidual {s : Schedule} {hs : s.Valid} (D : Chain s hs)
    (u : SpinTower s) (l : Fin (s.J+1)) (a : Fin s.n) (x : s.LevelSite false l) : ℝ :=
  letI := s.levelNeZero hs false l
  (D.K false l *ᵥ fun y => (u l y : Amb s.n) a) x

/-- Use the actual minimum witness on one reverse step to propagate the local estimates. -/
theorem tower_step {rate row t₀ η C₀ C_radius : ℝ} {b₁ : ℕ}
    (hr : r.Valid) (D : Chain (r.schedule H β R) hs) (hD : r.ChainValid D)
    (ha : 0 < rate) (har : rate ≤ r.ac) (hrow₀ : 0 ≤ row)
    (hrow : ∀ i x y, |D.K false i x y| ≤ row*Real.exp (-rate*siteDist x y))
    (i : Fin ((r.schedule H β R).J+1)) {k s m j : ℕ} (hj : j < k)
    (o : SiteTower (r.schedule H β R)) (u v : SpinTower (r.schedule H β R))
    {window : ℝ} (hp : RefinedPair D r.φ r.t b₁ η C₀ C_radius r.τzero t₀ window i k o u v)
    (hwin : (s+k*(2*m+2) : ℕ) ≤ window)
    (hsize : 4*(L^k*(s+k*(2*m+2)))+1 ≤ (r.schedule H β R).sideAt false (depthLevel i j))
    {d M : ℝ} (hd : 0 ≤ d) (hdt : d < 4*r.t.τ)
    (hacc : 0 ≤ reverseAccuracy L r.τzero t₀ (j+1))
    (hc : ∀ e : Bond ((r.schedule H β R).sideAt false (depthLevel i j)),
      e.1 ∈ ball (o (depthLevel i j)) (windowRadius L k s m j) →
      chord (u (depthLevel i j)) e ≤ d)
    (hJ : ∀ x ∈ ball (o (depthLevel i j)) (windowRadius L k s m j), ∀ a : Fin 3,
      |levelResidual D u (depthLevel i j) a x| ≤ M) :
    let E := reverseAccuracy L r.τzero t₀ (j+1)+r.Cquad/2*d^2+
      r.Cquad*Real.exp (-rate*m)
    let j' := depthLevel i (j+1)
    (∀ e : Bond ((r.schedule H β R).sideAt false j'),
      e.1 ∈ ball (o j') (windowRadius L k s m (j+1)) →
      chord (u j') e ≤ (r.Cpred/L)*d+2*E) ∧
    (∀ x ∈ ball (o j') (windowRadius L k s m (j+1)), ∀ a : Fin 3,
      |levelResidual D u j' a x| ≤
        r.Cpred/(L : ℝ)^2*(M+r.Cquad/D.b j'.val+
          2*row*CompactMargins.expMass (rate/2)*Real.exp (-(rate/2)*m)) +
        row*CompactMargins.expMass (rate/2)*
          (E+(1+r.B*CompactMargins.expMass r.aPred)*Real.exp (-(rate/2)*m))) ∧
    ∀ x ∈ ball (o j') (windowRadius L k s m (j+1)),
      let l := depthStep i j (by have := hp.1; omega)
      ‖(u l.castSucc x : Amb (r.schedule H β R).n) -
        u l.succ (((r.schedule H β R).grid hs false l).index x)‖ ≤
        E+r.B*(2/r.aPred)*CompactMargins.expMass (r.aPred/2)*d := by
  have hki := hp.1
  let l := depthStep i j (by omega)
  have hl₀ : i.val-k ≤ l.val := by dsimp [l]; omega
  have hli : l.val < i.val := by dsimp [l]; omega
  have hIndex : i.val-l.val = j+1 := by dsimp [l]; omega
  have heq : l.succ = depthLevel i j := Fin.ext (by dsimp [l]; omega)
  let g := (r.schedule H β R).grid hs false l
  have hleg : g.Legal := (hD.2.2.1 false l).1
  have hL : 1 ≤ L := by have := hr.2.1; omega
  obtain ⟨hcorner, _, S, hS, htrack⟩ := hp.2.2.2 l hl₀ hli
  let P := chainWindowStep hr D hD ha har hrow₀ hrow l S hS
  have hchart : u l.succ ∈ chart (4*r.t.τ) := by
    let := (r.schedule H β R).levelNeZero hs false l.succ
    have hl : l.succ.val = l.val+1 := rfl
    exact (output_chords hr _ (hp.2.1 l.succ (by omega) (by omega)).1).1
  have hrad := radius_buffer hL k s m j hj
  have hsz : 4*windowRadius L k s m j+1 ≤ g.coarse := by
    change 4*windowRadius L k s m j+1 ≤ (r.schedule H β R).sideAt false l.succ
    rw [heq]
    have hh := radius_le_max hL k s m j hj.le
    omega
  let := (r.schedule H β R).levelNeZero hs false l.succ
  have htrk (x : g.X)
      (hx : x ∈ ball (refineCorner g (o l.succ)) (windowRadius L k s m (j+1)+m+1)) :
      dist (u l.castSucc x) (S (u l.succ) x) ≤ reverseAccuracy L r.τzero t₀ (j+1) := by
    have hpar := parent_mem_ball hleg (o l.succ) (windowRadius L k s m j-m)
      (DelPairedReverse.ball_mono hrad.2 hx)
    have hwinBound : windowRadius L k s m j-m ≤ Nat.ceil (window*(L : ℝ)^j) := by
      refine (Nat.sub_le _ _).trans (Nat.cast_le.mp (?_ : (windowRadius L k s m j : ℝ) ≤ _))
      apply le_trans _ (Nat.le_ceil _)
      unfold windowRadius
      rw [Nat.cast_mul, Nat.cast_pow, mul_comm window]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hsub : s+(k-j)*(2*m+2) ≤ s+k*(2*m+2) :=
        Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) _
      exact (Nat.cast_le.mpr hsub).trans hwin
    have hIndex' : i.val-l.val-1 = j := by omega
    have hh := (htrack x (by
      change g.index x ∈ ball (o l.succ) (Nat.ceil (window*(L : ℝ)^(i.val-l.val-1)))
      rw [hIndex']
      exact DelPairedReverse.ball_mono hwinBound hpar)).1
    change _ ≤ reverseAccuracy L r.τzero t₀ (i.val-l.val) at hh
    rwa [hIndex] at hh
  have hc' : ∀ e : Bond g.coarse, e.1 ∈ ball (o l.succ) (windowRadius L k s m j) →
      chord (u l.succ) e ≤ d := by
    let F := fun t : Fin ((r.schedule H β R).J+1) =>
      ∀ e : Bond ((r.schedule H β R).sideAt false t),
        e.1 ∈ ball (o t) (windowRadius L k s m j) → chord (u t) e ≤ d
    exact (congrArg F heq).mpr hc
  have hJ' : ∀ x ∈ ball (o l.succ) (windowRadius L k s m j), ∀ a : Fin 3,
      |levelResidual D u l.succ a x| ≤ M := by
    let F := fun t : Fin ((r.schedule H β R).J+1) =>
      ∀ x ∈ ball (o t) (windowRadius L k s m j), ∀ a : Fin 3, |levelResidual D u t a x| ≤ M
    exact (congrArg F heq).mpr hJ
  have hh := P.propagate hleg (o l.succ) (u l.succ) (u l.castSucc)
    (windowRadius L k s m j) (windowRadius L k s m (j+1)) m hsz
    hrad hd hdt hacc hchart hc' hJ' htrk
  have hcorner' : o (depthLevel i (j+1)) = refineCorner g (o l.succ) := hcorner
  refine ⟨fun e he => hh.1 e ?_, fun x hx a => hh.2.1 x ?_ a, fun x hx => hh.2.2 x ?_⟩
  · change e.1 ∈ ball (refineCorner g (o l.succ)) _
    rw [← hcorner']
    exact he
  · change x ∈ ball (refineCorner g (o l.succ)) _
    rw [← hcorner']
    exact hx
  · change x ∈ ball (refineCorner g (o l.succ)) _
    rw [← hcorner']
    exact DelPairedReverse.ball_mono (by omega) hx

/-- Chords and residuals of each tracked sample are controlled uniformly in depth. -/
theorem tower_estimates {rate row t₀ η C₀ C_radius : ℝ} {b₁ : ℕ}
    (hr : r.Valid) (D : Chain (r.schedule H β R) hs) (hD : r.ChainValid D)
    (ha : 0 < rate) (har : rate ≤ r.ac) (hrow₀ : 0 ≤ row)
    (hrow : ∀ i x y, |D.K false i x y| ≤ row*Real.exp (-rate*siteDist x y))
    (i : Fin ((r.schedule H β R).J+1)) (k s m : ℕ)
    (o : SiteTower (r.schedule H β R)) (u v : SpinTower (r.schedule H β R))
    {window : ℝ} (hp : RefinedPair D r.φ r.t b₁ η C₀ C_radius r.τzero t₀ window i k o u v)
    (hwin : (s+k*(2*m+2) : ℕ) ≤ window)
    (hsize : ∀ j ≤ k,
      4*(L^k*(s+k*(2*m+2)))+1 ≤ (r.schedule H β R).sideAt false (depthLevel i j))
    {M B : ℝ} (hM : row*CompactMargins.expMass rate ≤ M)
    (hbudget : let q := (L : ℝ)^(-(9/10 : ℝ))
      ∀ j < k,
        let d := r.τzero*q^j
        let b := D.b (depthLevel i (j+1)).val
        let E := reverseAccuracy L r.τzero t₀ (j+1)+r.Cquad/2*d^2+
          r.Cquad*Real.exp (-rate*m)
        0 ≤ reverseAccuracy L r.τzero t₀ (j+1) ∧
        (r.Cpred/L)*d+2*E ≤ r.τzero*q^(j+1) ∧
        r.Cpred/(L : ℝ)^2*(M*(q^2)^j+r.Cquad/b+
            2*row*CompactMargins.expMass (rate/2)*Real.exp (-(rate/2)*m)) +
          row*CompactMargins.expMass (rate/2)*
            (E+(1+r.B*CompactMargins.expMass r.aPred)*Real.exp (-(rate/2)*m)) ≤
              M*(q^2)^(j+1) ∧
        E+r.B*(2/r.aPred)*CompactMargins.expMass (r.aPred/2)*d ≤ B*q^j) :
    let q := (L : ℝ)^(-(9/10 : ℝ))
    (∀ j ≤ k,
      let l := depthLevel i j
      (∀ e : Bond ((r.schedule H β R).sideAt false l),
        e.1 ∈ ball (o l) (windowRadius L k s m j) → chord (u l) e ≤ r.τzero*q^j) ∧
      ∀ x ∈ ball (o l) (windowRadius L k s m j), ∀ a : Fin 3,
        |levelResidual D u l a x| ≤ M*(q^2)^j) ∧
    ∀ j, ∀ hj : j < k, let l := depthStep i j (by have := hp.1; omega)
      ∀ x ∈ ball (o l.castSucc) (windowRadius L k s m (j+1)),
        ‖(u l.castSucc x : Amb (r.schedule H β R).n) -
          u l.succ (((r.schedule H β R).grid hs false l).index x)‖ ≤ B*q^j := by
  let q := (L : ℝ)^(-(9/10 : ℝ))
  have hL : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by have := hr.2.1; omega)
  have hq : 0 < q := by positivity
  have hq₁ : q ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL (by norm_num)
  obtain ⟨hτ, ht⟩ : 0 < r.τzero ∧ r.τzero < r.t.τ/8 := by
    unfold Rules.Valid at hr
    tauto
  have hlevels :
    ∀ j ≤ k,
      let l := depthLevel i j
      (∀ e : Bond ((r.schedule H β R).sideAt false l),
        e.1 ∈ ball (o l) (windowRadius L k s m j) → chord (u l) e ≤ r.τzero*q^j) ∧
      ∀ x ∈ ball (o l) (windowRadius L k s m j), ∀ a : Fin 3,
        |levelResidual D u l a x| ≤ M*(q^2)^j := by
    intro j hj
    induction j with
    | zero =>
      have h0 : depthLevel i 0 = i := Fin.ext (Nat.sub_zero _)
      have hbase := (show
        (∀ e : Bond ((r.schedule H β R).sideAt false i),
          e.1 ∈ ball (o i) (windowRadius L k s m 0) → chord (u i) e ≤ r.τzero) ∧
        (∀ x ∈ ball (o i) (windowRadius L k s m 0), ∀ a : Fin 3, |levelResidual D u i a x| ≤ M)
          from by
        let := (r.schedule H β R).levelNeZero hs false i
        have hb := (output_chords hr _ (hp.2.1 i (Nat.sub_le _ _) le_rfl).1).2
        exact ⟨fun e _ => hb e, fun x _ a =>
          (initial_residual ha hrow₀ (hrow i) (u i) x a).trans hM⟩)
      have he := (congrArg (fun (l : Fin ((r.schedule H β R).J+1)) =>
        (∀ e : Bond ((r.schedule H β R).sideAt false l),
          e.1 ∈ ball (o l) (windowRadius L k s m 0) → chord (u l) e ≤ r.τzero) ∧
        (∀ x ∈ ball (o l) (windowRadius L k s m 0), ∀ a : Fin 3, |levelResidual D u l a x| ≤ M))
        h0).mpr hbase
      simpa only [pow_zero, mul_one] using he
    | succ j ih =>
      have hjk : j < k := hj
      obtain ⟨hc, hJ⟩ := ih hjk.le
      obtain ⟨hacc, hb, hres, _⟩ := hbudget j hjk
      have hd : 0 ≤ r.τzero*q^j := by positivity
      have hdt : r.τzero*q^j < 4*r.t.τ :=
        (mul_le_of_le_one_right hτ.le (pow_le_one₀ hq.le hq₁)).trans_lt (by linarith)
      have h := tower_step hr D hD ha har hrow₀ hrow i hjk o u v hp hwin
        (hsize j hjk.le) (M := M*(q^2)^j) hd hdt hacc hc hJ
      exact ⟨fun e he => (h.1 e he).trans hb, fun x hx a => (h.2.1 x hx a).trans hres⟩

  dsimp only
  refine ⟨hlevels, ?_⟩
  intro j hj x hx
  have hki := hp.1
  obtain ⟨hc, hJ⟩ := hlevels j hj.le
  obtain ⟨hacc, _, _, hv⟩ := hbudget j hj
  have hd : 0 ≤ r.τzero*q^j := by positivity
  have hdt : r.τzero*q^j < 4*r.t.τ :=
    (mul_le_of_le_one_right hτ.le (pow_le_one₀ hq.le hq₁)).trans_lt (by linarith)
  have h := tower_step hr D hD ha har hrow₀ hrow i hj o u v hp hwin
    (hsize j hj.le) (M := M*(q^2)^j) hd hdt hacc hc hJ
  exact (h.2.2 x hx).trans hv

/-- The data of a refined pair can be used for either one of its two samples. -/
theorem refinedPair_symm {D : Chain (r.schedule H β R) hs} {b₁ : ℕ}
    {η C₀ C_radius t₀ window : ℝ} {i : Fin ((r.schedule H β R).J+1)}
    {k : ℕ} {o : SiteTower (r.schedule H β R)} {u v : SpinTower (r.schedule H β R)}
    (hp : RefinedPair D r.φ r.t b₁ η C₀ C_radius r.τzero t₀ window i k o u v) :
    RefinedPair D r.φ r.t b₁ η C₀ C_radius r.τzero t₀ window i k o v u := by
  refine ⟨hp.1, fun l h₀ h₁ => (hp.2.1 l h₀ h₁).symm,
    fun x hx => (hp.2.2.1 x hx).symm, fun l h₀ h₁ => ?_⟩
  obtain ⟨ho, ha, S, hS, ht⟩ := hp.2.2.2 l h₀ h₁
  exact ⟨ho, fun x hx => (ha x hx).symm, S, hS, fun x hx => (ht x hx).symm⟩

end SigmaModel.DelRefinementEstimates


