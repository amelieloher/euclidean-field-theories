module

public import SigmaModel.Proofs.Del.Insertion.Level
public import SigmaModel.Proofs.Del.Insertion.Tools
import SigmaModel.Proofs.Del.ReverseCost

/-!
# The bias of one level and the squares of p.del.insert
Measurability of the two biases under the output law, and the squares about a coarse face and
its fine corner. P2:L4028-4036, L4060-4063.
-/

@[expose] public section

open SigmaModel.Compact SigmaModel.Hist SigmaModel.Stiff SigmaModel.Grad SigmaModel.Del
open SigmaModel.DelDiskChange
open MeasureTheory ProbabilityTheory
open scoped ENNReal ContDiff

namespace SigmaModel.DelInsertion

section

variable {L : ℕ} {r : Rules 3 L} {H β : ℝ} {R : ℕ} {hs : (r.schedule H β R).Valid}

theorem bias_level (hC : DelCombinedCost.Stmt) (r : Rules 3 L) (hr : r.Valid) (u c : ℝ)
    (hu : 0 < u) (hua : u ≤ r.α/16) (hc : 0 < c) :
    ∃ H₀ : ℝ, 1 ≤ H₀ ∧
    ∀ (H β : ℝ) (R : ℕ) (hs : (r.schedule H β R).Valid), H₀ ≤ H →
    ∀ D : Chain (r.schedule H β R) hs, r.ChainValid D →
    ∀ K : ReverseKernels (r.schedule H β R) hs false,
    ∀ (f : Config ((r.schedule H β R).LevelSite false 0) 3 → ℂ)
      (l : Fin (r.schedule H β R).J),
      letI := (r.schedule H β R).levelNeZero hs false l.castSucc
      letI := (r.schedule H β R).levelNeZero hs false l.succ
      letI := (D.steps false l).order
      let g := (r.schedule H β R).grid hs false l
      let p := (D.steps false l).data
      Measurable (projected K f l.castSucc) →
      ContDiffOn ℝ ∞ (normalizedExtension (projected K f l.castSucc))
        (ambientChart (chart r.t.τ)) →
      costIntegrable r.t (D.b l.val) r.Kvel ((D.laws false).U l.castSucc)
        (irregularWeights (r.schedule H β R) hs r.φ D.b (D.incoming false) (D.incoming true)
          l.castSucc) (projected K f l.castSucc) →
      ∀ W : ConditionalData g 2, W.φ = r.φ → W.tests = r.t → W.b = D.b l.val →
      W.incoming = D.incoming false l → W.centres = (D.laws false).centres l →
      W.Z = (D.laws false).Zstep l →
      (∃ Sstar, CompactCentreEstimates g r.φ W.incoming W.b r.t.τ r.t.kpen
        r.t.δ r.t.σ r.Cc r.ac r.Ader r.j Sstar W.centres) →
      ∀ o, AEMeasurable (fun V => ENNReal.ofReal
          (DelReverseCost W p u c (projected K f l.castSucc) o V))
          ((D.laws false).LevelLaw r.t D.b l.succ) ∧
        ∫⁻ V, ENNReal.ofReal (DelReverseCost W p u c (projected K f l.castSucc) o V)
          ∂(D.laws false).LevelLaw r.t D.b l.succ ≤ reverseBias D u c K f l o := by
  have hr' := hr
  obtain ⟨-,hL,-,-,-,-,-,-,-,hα,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,hCm,hcD,hcP,hKv,hmb,-⟩ := hr'
  obtain ⟨C',b₀,hC',hb₀,hC⟩ := hC L r.Cmove r.α r.cDrop r.cPath u c r.Kvel r.metricBound hL hCm
    hα hcD hcP hu hua hc hKv (by linarith)
    r.t (reserved hr) r.Pmove r.s₀
  refine ⟨b₀,hb₀,?_⟩
  intro H β R hs hH D hD K f l g p hFm hFs hFi W w1 w2 w3 w4 w5 w6 hS o
  let _ := (r.schedule H β R).levelNeZero hs false l.castSucc
  let _ := (r.schedule H β R).levelNeZero hs false l.succ
  let _ := (D.steps false l).order
  have hin := observation_input hr hD l W w1 w2 w3 w4 w5 w6 hS
  have hbH : H ≤ D.b l.val := hD.2.2.2.1.2.2.1 l.val l.isLt.le
  have hmet := hD.2.2.2.2.2.1 l.castSucc
  have hguard := hD.2.2.2.2.1 false l.succ
  obtain ⟨k1,-⟩ := hC ((r.schedule H β R).grid hs false l) W (D.steps false l).data
    ((r.schedule H β R).trialRatio D.b l) (D.allocation false l) rfl
    (by rw [w3]; exact hH.trans hbH) w2 hin
    (irregularWeights (r.schedule H β R) hs r.φ D.b (D.incoming false) (D.incoming true)
      l.castSucc) (by rw [w2]; exact hmet) (projected K f l.castSucc) hFm
    (by rw [w2]; exact hFs) (by rw [w2,w3,w4]; exact hFi)
  have hpos : 0 < D.b l.val := hD.2.2.2.1.1.2.2.1 l.val l.isLt.le
  have hbθ : W.b*(r.schedule H β R).trialRatio D.b l = D.b (l.val+1 : ℕ) := by
    rw [w3]; unfold Schedule.trialRatio
    rw [mul_div_cancel₀ _ hpos.ne']; push_cast; rfl
  have hUU : ∀ V ∈ chart r.t.τ, W.output ((r.schedule H β R).trialRatio D.b l) V =
      (D.laws false).U l.succ V := by
    intro V hV
    rw [((hD.1 false).1.2.2 l V hV).2]
    unfold ConditionalData.output
    rw [mul_comm,hbθ,w1,w2,w3,w4,w5,w6]
    push_cast
    rfl
  have hμ : omittedLaw W.tests (W.b*(r.schedule H β R).trialRatio D.b l)
      (W.output ((r.schedule H β R).trialRatio D.b l)) ∅ =
        (D.laws false).LevelLaw r.t D.b l.succ := by
    rw [w2,hbθ]
    exact (omitted_congr r.t _ hUU ∅).trans (omitted_empty hguard.1 _ _)
  have k2 := k1 o ∅
  rw [hμ] at k2
  refine ⟨k2.aestronglyMeasurable.aemeasurable.ennreal_ofReal,?_⟩
  unfold reverseBias
  refine le_trans (le_of_eq ?_) (le_iSup _ (∅ : Finset ((r.schedule H β R).LevelSite false l.succ)))
  have h9 : levelOmission (D.laws false) r.t D.b l.succ ∅ =
      (D.laws false).LevelLaw r.t D.b l.succ := by
    unfold levelOmission; simp
  rw [h9]
  refine lintegral_congr fun V => ?_
  rw [delReverseCost_eq D l u c (projected K f l.castSucc) o V W w1 w2 w3 w4 w5 w6]

theorem removal_none_nonneg {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X]
    [DecidableEq Y] [Fintype J] [LinearOrder J] {R n : ℕ} [NeZero R]
    (h : StepData X Y (Site R R) J n) (u₀ : ℝ) (f : Config X n → ℂ) (r : State X Y n) :
    0 ≤ historyRemoval h u₀ none f r := by
  unfold historyRemoval StepData.form
  refine integral_nonneg fun γ => Finset.sum_nonneg fun j _ => ?_
  split
  · exact le_rfl
  · positivity

theorem ucost_ge (D : Chain (r.schedule H β R) hs) (u c Kv : ℝ)
    (K : ReverseKernels (r.schedule H β R) hs false)
    (f : Config ((r.schedule H β R).LevelSite false 0) 3 → ℂ) (l : Fin (r.schedule H β R).J) :
    Pcost D r.φ r.t Kv K f l.castSucc ≤ Ucost D r.φ r.t Kv u c K f l := by
  unfold Ucost
  refine le_add_of_nonneg_right (mul_nonneg (Real.exp_pos _).le ?_)
  unfold Rcost removalCost
  let _ := (D.steps false l).order
  refine add_nonneg (integral_nonneg fun V => integral_nonneg fun q =>
    removal_none_nonneg _ _ _ _) (Finset.sum_nonneg fun o _ => Real.sSup_nonneg ?_)
  rintro _ ⟨E,rfl⟩
  exact integral_nonneg fun V => integral_nonneg fun q => removal_nonneg _ _ _ _ _

end

/-- The strength of a level is at most the one of the level below plus a constant. -/
theorem strength_up {L : ℕ} (r : Rules 3 L) (hr : r.Valid) :
    ∃ G : ℝ, 0 < G ∧ ∀ (H β : ℝ) (R : ℕ) (hs : (r.schedule H β R).Valid),
      ∀ D : Chain (r.schedule H β R) hs, r.ChainValid D →
      ∀ m : ℕ, m < (r.schedule H β R).J → D.b (m+1 : ℕ) ≤ D.b (m : ℕ)+G := by
  have hCL : 0 < r.CL := hr.2.2.2.2.2.2.1
  have hc : 0 < r.cρ := by
    obtain ⟨-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,h,-⟩ := hr; exact h
  have hρ : 0 < r.ρ ∧ r.ρ < 1 := by
    obtain ⟨-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,h1,h2,-⟩ := hr; exact ⟨h1,h2⟩
  refine ⟨|stiffGamma 3 L|+|stiffGamma 3 L|+3*r.CL+1,by positivity,?_⟩
  intro H β R hs D hD m hm
  have hH1 : 1 ≤ H := hs.2.2.2.2.1
  obtain ⟨-,-,hbH,hstep,-,-⟩ := hD.2.2.2.1
  have h := hstep ⟨m,hm⟩
  have hb : 1 ≤ D.b (m : ℕ) := hH1.trans (hbH m hm.le)
  have h1 : r.ρ^m ≤ 1 := pow_le_one₀ hρ.1.le hρ.2.le
  have h2 : D.b (m:ℕ)^(-(3/2:ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hb (by norm_num)
  have h3 : Real.exp (-r.cρ*(r.schedule H β R).sideAt true (m+1)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have : (0:ℝ) ≤ (r.schedule H β R).sideAt true (m+1) := Nat.cast_nonneg _
    nlinarith
  have h4 : |stiffGamma 3 L/(2*Real.pi*D.b (m:ℕ))| ≤ |stiffGamma 3 L| := by
    rw [abs_div]
    refine div_le_self (abs_nonneg _) ?_
    rw [abs_of_pos (by positivity)]
    nlinarith [Real.pi_gt_three]
  have h5 := (abs_le.1 h).2
  have h6 := (abs_le.1 h4).1
  have h7 := neg_abs_le (stiffGamma 3 L)
  have h8 : r.CL*(r.ρ^m+D.b (m:ℕ)^(-(3/2:ℝ))+
      Real.exp (-r.cρ*(r.schedule H β R).sideAt true (m+1))) ≤ r.CL*3 :=
    mul_le_mul_of_nonneg_left (by linarith) hCL.le
  change D.b (m+1:ℕ)-D.b (m:ℕ)+stiffGamma 3 L+stiffGamma 3 L/(2*Real.pi*D.b (m:ℕ)) ≤
    r.CL*(r.ρ^m+D.b (m:ℕ)^(-(3/2:ℝ))+
      Real.exp (-r.cρ*(r.schedule H β R).sideAt true (m+1))) at h5
  linarith

/-- P2:L4055-4058. A uniform child gives the factor L⁻². -/
theorem average_children {ι : Type*} (s : Finset ι) {n : ℝ} (hn : 0 < n) (hs : n ≤ s.card)
    {x z : ℝ≥0∞} {y : ι → ℝ≥0∞} (h : ∀ i ∈ s, x ≤ 2*y i+z) :
    x ≤ ENNReal.ofReal (2/n)*∑ i ∈ s, y i+z := by
  have hc : (0:ℝ) < s.card := hn.trans_le hs
  have h0 : (s.card : ℝ≥0∞) ≠ 0 := by
    have : s.card ≠ 0 := by exact_mod_cast hc.ne'
    exact_mod_cast this
  have ht : (s.card : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have h1 : (s.card : ℝ≥0∞)*x ≤ 2*∑ i ∈ s, y i+s.card*z := by
    calc (s.card : ℝ≥0∞)*x = ∑ i ∈ s, x := by rw [Finset.sum_const,nsmul_eq_mul]
      _ ≤ ∑ i ∈ s, (2*y i+z) := Finset.sum_le_sum h
      _ = _ := by rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,nsmul_eq_mul]
  have h2 : (s.card : ℝ≥0∞)⁻¹*2 ≤ ENNReal.ofReal (2/n) := by
    have h3 : (s.card : ℝ≥0∞)⁻¹*2 = ENNReal.ofReal (2/(s.card : ℝ)) := by
      rw [ENNReal.ofReal_div_of_pos hc,ENNReal.div_eq_inv_mul,ENNReal.ofReal_natCast]
      norm_num
    rw [h3]
    exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_left (by norm_num) hn hs)
  calc x = (s.card : ℝ≥0∞)⁻¹*(s.card*x) := by
        rw [← mul_assoc,ENNReal.inv_mul_cancel h0 ht,one_mul]
    _ ≤ (s.card : ℝ≥0∞)⁻¹*(2*∑ i ∈ s, y i+s.card*z) := mul_le_mul_right h1 _
    _ = ((s.card : ℝ≥0∞)⁻¹*2)*∑ i ∈ s, y i+z := by
        rw [mul_add,← mul_assoc,← mul_assoc,ENNReal.inv_mul_cancel h0 ht,one_mul]
    _ ≤ _ := add_le_add (mul_le_mul_left h2 _) le_rfl

theorem sum_children (hF : DelChildFaces.Stmt) {g : Grid} (hg : g.Legal) (y : g.X → ℝ≥0∞) :
    ∑ p, ∑ x ∈ g.block p, y x = ∑ x, y x := by
  classical
  calc ∑ p, ∑ x ∈ g.block p, y x = ∑ p, ∑ x, if x ∈ g.block p then y x else 0 := by
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [← Finset.sum_filter]
        exact Finset.sum_congr (by ext; simp) fun _ _ => rfl
    _ = ∑ x, ∑ p, if x ∈ g.block p then y x else 0 := Finset.sum_comm
    _ = _ := by
        refine Finset.sum_congr rfl fun x _ => ?_
        obtain ⟨p,hp,hu⟩ := (hF g hg).2.1 x
        rw [Finset.sum_eq_single p (fun q _ hq => ite_eq_right fun h => hq (hu q h))
          (fun h => absurd (Finset.mem_univ p) h)]
        exact ite_eq_left hp

/-- The bound for each fine phase passes to the averages. -/
theorem average_le' {β : Type*} [MeasurableSpace β] (σ : Measure β) [IsProbabilityMeasure σ]
    {X Y : Fin 2 → β → ℝ≥0∞} {B c : ℝ≥0∞} (hc : c ≠ ⊤)
    (h : ∀ s w w', X s w ≤ c*Y s w'+B) :
    (∑ s, ∫⁻ w, X s w ∂σ)/2 ≤ c*((∑ s, ∫⁻ w, Y s w ∂σ)/2)+B := by
  have h1 : ∀ s w, X s w ≤ B+c*∫⁻ w', Y s w' ∂σ := by
    intro s w
    calc X s w = ∫⁻ _, X s w ∂σ := by rw [lintegral_const,measure_univ,mul_one]
      _ ≤ ∫⁻ w', (B+c*Y s w') ∂σ := lintegral_mono fun w' => (h s w w').trans_eq (add_comm _ _)
      _ = _ := by
          rw [lintegral_add_left measurable_const,lintegral_const,measure_univ,mul_one,
            lintegral_const_mul' _ _ hc]
  have h2 := average_le σ (X := X) (Y := fun s _ => ∫⁻ w', Y s w' ∂σ) hc h1
  simp only [lintegral_const,measure_univ,mul_one] at h2
  exact h2.trans_eq (add_comm _ _)

theorem corner_inj (hF : DelChildFaces.Stmt) {g : Grid} (hg : g.Legal) :
    Function.Injective (refineCorner g) := fun y y' h =>
  ((hF g hg).1 y).2.symm.trans ((congrArg g.index h).trans ((hF g hg).1 y').2)

/-- Membership in a square, one coordinate at a time. -/
theorem coord_of_mem_ball {R : ℕ} [NeZero R] {x o : Site R R} {r : ℕ}
    (h : x ∈ Compact.ball o r) :
    (x.1-o.1).valMinAbs.natAbs ≤ r ∧ (x.2-o.2).valMinAbs.natAbs ≤ r := by
  obtain ⟨⟨i,hi,h1⟩,j,hj,h2⟩ := DelPairedReverse.mem_ball_iff.1 h
  have key : ∀ (a b : ZMod R) (i : ℕ), i < 2*r+1 → a = b-r+i →
      (a-b).valMinAbs.natAbs ≤ r := by
    intro a b i hi hab
    have h3 : (((i:ℤ)-r : ℤ) : ZMod R) = a-b := by rw [hab]; push_cast; ring
    have h4 := ZMod.natAbs_min_of_le_div_two R (a-b).valMinAbs ((i:ℤ)-r)
      ((ZMod.coe_valMinAbs _).trans h3.symm) (ZMod.natAbs_valMinAbs_le _)
    omega
  exact ⟨key _ _ i hi h1,key _ _ j hj h2⟩

theorem mem_ball_of_coord {R : ℕ} [NeZero R] {x o : Site R R} {r : ℕ}
    (h1 : (x.1-o.1).valMinAbs.natAbs ≤ r) (h2 : (x.2-o.2).valMinAbs.natAbs ≤ r) :
    x ∈ Compact.ball o r := by
  have h0 : ∀ o : ZMod R, ∃ i < 2*0+1, o = o-(0:ℕ)+(i:ℕ) := fun o => ⟨0,by omega,by simp⟩
  obtain ⟨i,hi,e1⟩ := DelPairedReverse.ball_coord (h0 o.1) h1
  obtain ⟨j,hj,e2⟩ := DelPairedReverse.ball_coord (h0 o.2) h2
  rw [Nat.zero_add] at hi hj e1 e2
  exact DelPairedReverse.mem_ball_iff.2 ⟨⟨i,hi,e1⟩,j,hj,e2⟩

/-- P2:L4005-4009. The children of a square lie in a square about the corner. -/
theorem children_square (hF : DelChildFaces.Stmt) {g : Grid} (hg : g.Legal) (o : g.Y) (m : ℕ)
    (x : g.X) (hx : g.index x ∈ Compact.ball o m) :
    x ∈ Compact.ball (refineCorner g o) (g.L*m+3*g.L) := by
  obtain ⟨h1,h2⟩ := coord_of_mem_ball hx
  exact mem_ball_of_coord (corner_coord hF hg x.1 o.1 h1) (corner_coord hF hg x.2 o.2 h2)

/-- P2:L4013-4014. The two draws agree beyond radius 3LDs about the corner. -/
theorem agree_square (hF : DelChildFaces.Stmt) {g : Grid} (hg : g.Legal) {D s : ℝ}
    (hDs : 0 ≤ 2*D*s) (p : g.Y) (w : ℕ) (hw : (w : ℝ)+6 ≤ D*s) (x : g.X)
    (hx : g.index x ∈ neighbourhood (Compact.ball p (Nat.ceil (2*D*s)+1)) w) :
    x ∈ Compact.ball (refineCorner g p) (Nat.ceil (3*g.L*D*s)) := by
  refine DelPairedReverse.ball_mono ?_ (children_square hF hg p _ x
    (DelPairedReverse.nbhd_ball subset_rfl hx))
  have h1 : (Nat.ceil (2*D*s) : ℝ) ≤ 2*D*s+1 := (Nat.ceil_lt_add_one hDs).le
  have h3 : ((g.L*(Nat.ceil (2*D*s)+1+w)+3*g.L : ℕ) : ℝ) ≤ 3*g.L*D*s := by
    push_cast
    have h4 : (Nat.ceil (2*D*s) : ℝ)+1+w+3 ≤ 3*(D*s) := by linarith
    have h5 := mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg g.L : (0:ℝ) ≤ g.L)
    linarith
  exact_mod_cast h3.trans (Nat.le_ceil _)

/-- The sides of all levels exceed the three thresholds. -/
theorem side_bounds {L : ℕ} (hL : (1:ℝ) ≤ L) {D s s₀ : ℝ} (hDs : 0 ≤ D*s) (hs₀ : 0 ≤ s₀)
    {n : ℕ} (h : Nat.ceil (100000*(L*D*s+s₀+1))+1 ≤ n) :
    100000*(L*D*s+s₀+1) < (n : ℝ) ∧ 100000*(D*s+s₀+1) < (n : ℝ) ∧
      100000*(D*s+1) < (n : ℝ) := by
  have h2 : (Nat.ceil (100000*(L*D*s+s₀+1)) : ℝ)+1 ≤ n := by exact_mod_cast h
  have h3 := Nat.le_ceil (100000*(L*D*s+s₀+1))
  have h4 : D*s ≤ L*D*s := by nlinarith
  exact ⟨by linarith,by linarith,by linarith⟩

theorem mem_ball_of_norm {R : ℕ} [NeZero R] {p x : Site R R} {a : ℝ}
    (h : ‖faceOffset p x‖ ≤ a) : x ∈ Compact.ball p (Nat.ceil a+1) := by
  have h1 : ∀ i, |faceOffset p x i| ≤ a := fun i => by
    have := PiLp.norm_apply_le (faceOffset p x) i
    exact (by simpa using this : |faceOffset p x i| ≤ ‖faceOffset p x‖).trans h
  have a0 := h1 0
  have b0 := h1 1
  simp only [faceOffset,faceSite] at a0 b0
  have key : ∀ z : ℤ, |(z:ℝ)+1/2| ≤ a → z.natAbs ≤ Nat.ceil a+1 := by
    intro z hz
    have h2 : |(z:ℝ)| ≤ (Nat.ceil a+1 : ℕ) := by
      have h3 := abs_sub_abs_le_abs_sub (z:ℝ) (-(1/2))
      rw [sub_neg_eq_add,abs_neg,abs_of_pos (by norm_num : (0:ℝ) < 1/2)] at h3
      push_cast
      linarith [Nat.le_ceil a]
    rw [← Int.cast_abs,Int.abs_eq_natAbs] at h2
    exact_mod_cast h2
  exact mem_ball_of_coord (key _ (by simpa using a0)) (key _ (by simpa using b0))

/-- P2:L4013-4014. The separation of the paired reverse law is logarithmic in the scale. -/
theorem width_small {C₀ e D : ℝ} (hC : 0 < C₀) (he : 0 < e) (hD : 1 ≤ D) :
    ∃ s₀ : ℝ, 1 ≤ s₀ ∧ ∀ s ≥ s₀, ∀ n : ℕ, n ≤ (2*(Nat.ceil (2*D*s)+1)+1)^2 →
      (Nat.ceil (C₀*(1+Real.log ((2+(n:ℝ))/(e*s^(-6:ℝ))))) : ℝ)+6 ≤ D*s := by
  let A := |Real.log (83*D^2/e)|
  have hA : 0 ≤ A := abs_nonneg _
  let M := C₀*(1+A)+7+16*C₀
  have hM : 1 ≤ M := by
    have : 0 ≤ C₀*(1+A) := by positivity
    simp only [M]; linarith
  refine ⟨M^2,one_le_pow₀ hM,fun s hs n hn => ?_⟩
  have hs1 : 1 ≤ s := (one_le_pow₀ hM).trans hs
  have hs0 : 0 < s := by linarith
  have hq : M ≤ Real.sqrt s := Real.le_sqrt_of_sq_le hs
  have hq1 : 1 ≤ Real.sqrt s := hM.trans hq
  have hqq : Real.sqrt s*Real.sqrt s = s := Real.mul_self_sqrt hs0.le
  have hDs : 1 ≤ D*s := by nlinarith
  have hc : (Nat.ceil (2*D*s) : ℝ) ≤ 2*D*s+1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hn' : (n:ℝ) ≤ (2*((Nat.ceil (2*D*s) : ℝ)+1)+1)^2 := by exact_mod_cast hn
  have hn2 : 2+(n:ℝ) ≤ 83*(D*s)^2 := by
    have h1 : (2*((Nat.ceil (2*D*s) : ℝ)+1)+1)^2 ≤ (9*(D*s))^2 := by
      refine pow_le_pow_left₀ (by positivity) ?_ 2
      nlinarith
    nlinarith
  have hpow : s^(-6:ℝ) = (s^6)⁻¹ := by
    rw [Real.rpow_neg hs0.le]
    norm_cast
  have hlog : Real.log ((2+(n:ℝ))/(e*s^(-6:ℝ))) ≤ A+16*Real.sqrt s := by
    have h1 : (2+(n:ℝ))/(e*s^(-6:ℝ)) ≤ (83*D^2/e)*s^8 := by
      rw [hpow,div_le_iff₀ (by positivity)]
      calc 2+(n:ℝ) ≤ 83*(D*s)^2 := hn2
        _ = _ := by field_simp
    have h2 : Real.log s ≤ 2*Real.sqrt s := by
      have h3 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 hs0)
      rw [Real.log_sqrt hs0.le] at h3
      linarith
    calc Real.log ((2+(n:ℝ))/(e*s^(-6:ℝ))) ≤ Real.log ((83*D^2/e)*s^8) :=
          Real.log_le_log (by positivity) h1
      _ = Real.log (83*D^2/e)+8*Real.log s := by
          rw [Real.log_mul (by positivity) (by positivity),Real.log_pow]; norm_num
      _ ≤ _ := by linarith [le_abs_self (Real.log (83*D^2/e))]
  have hx : (Nat.ceil (C₀*(1+Real.log ((2+(n:ℝ))/(e*s^(-6:ℝ))))) : ℝ) ≤
      C₀*(1+A+16*Real.sqrt s)+1 := by
    refine (Nat.cast_le.2 (Nat.ceil_mono (mul_le_mul_of_nonneg_left
      (by linarith : 1+Real.log ((2+(n:ℝ))/(e*s^(-6:ℝ))) ≤ 1+A+16*Real.sqrt s)
        hC.le))).trans ?_
    exact (Nat.ceil_lt_add_one (by positivity)).le
  have h5 : C₀*(1+A+16*Real.sqrt s)+7 ≤ M*Real.sqrt s := by
    have : 0 ≤ C₀*(1+A)+7 := by positivity
    simp only [M]
    nlinarith
  have h6 : M*Real.sqrt s ≤ s := by nlinarith
  nlinarith

end SigmaModel.DelInsertion
