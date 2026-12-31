module

public import SigmaModel.Proofs.Cal.Trace.Component
public import SigmaModel.Proofs.Cal.Trace.Inputs
public import SigmaModel.Proofs.Cal.Trace.Parameters
public import SigmaModel.Proofs.Cal.Trace.Lag
public import SigmaModel.Proofs.Cal.CancelAnalytic.Patch

/-!
# Uniform removal of one harmonic rank in CalTrace, P2:L5143–5157
-/

public section

namespace SigmaModel.CalTrace

open MeasureTheory ProbabilityTheory Compact Stiff Cal Bg Filter
open scoped NNReal ENNReal

noncomputable section

variable {s : Schedule} {hs : s.Valid} {D : Chain s hs} {r : Rules} {E : Reference D true}
  {i w : Fin (s.J+1)}

theorem input_readout_moment (I : Inputs r) (hH : I.H₀ ≤ s.H) (hE : E.Valid r)
    {k : Fin (s.J+1)} (hik : i ≤ k) {V : Level s true k}
    (hV : V ∈ levelSupport D r.t true k) {p : ℝ≥0} (hp : 1 ≤ p) (x : s.LevelSite true i) :
    MemLp (fun z => readout D i x z.q) (p : ℝ≥0∞) (E.givenV k V) ∧
      euclidLp (E.givenV k V) p (fun z => readout D i x z.q) ≤ I.K p := by
  have hb : 0 < D.b i.val := (zero_lt_one.trans_le (I.hH₀.trans hH)).trans_le
    ((clock_bounds hE).2.2.1 i.val (by omega))
  exact readout_moment hik hb (I.moments p hp hH hE k V hV i) x

theorem end_bond_bound (I : Inputs r) (hH : I.H₀ ≤ s.H) (hE : E.Valid r)
    {ν : Measure (Level s true (Fin.last s.J))}
    (hν : Supported ν (levelSupport D r.t true (Fin.last s.J)))
    (hdepth : logScale (D.b w.val) ≤ depth w) (p : ℝ≥0) (hp : 1 ≤ p) :
    bondLp true w hs (E.restart w ((E.fromEnd ν).map (Run.v w))) p ≤
      (I.B p + 2) * spinNoise (D.b w.val) := by
  have hb : 0 < D.b w.val := (zero_lt_one.trans_le (I.hH₀.trans hH)).trans_le
    ((clock_bounds hE).2.2.1 w.val (by omega))
  have hbound := (I.bonds p hp hH hE (Fin.last s.J) ν hν).1 w (Fin.le_last w)
  have := fromEnd_prob hE hν.1
  have htwo := CalDeepNorm.bondLp_le_two (hs := hs) (Fin.last s.J) (E.fromEnd ν) p
  rw [restart_bondLp hE hν, add_mul]
  refine hbound.trans (add_le_add_right ?_ _)
  calc
    _ ≤ (1/2 : ℝ)^depth w * 2 := mul_le_mul_of_nonneg_left htwo (by positivity)
    _ ≤ spinNoise (D.b w.val) * 2 := mul_le_mul_of_nonneg_right
      (CalDeepNorm.half_pow_le_spinNoise hb hdepth) (by norm_num)
    _ = _ := mul_comm _ _

theorem axis_close (I : Inputs r) (hH : I.H₀ ≤ s.H) (hE : E.Valid r) (hr : r.Valid)
    (hiw : i ≤ w) (x : s.LevelSite true i) (e : Sph s.n)
    (he : (fun _ => e) ∈ levelSupport D r.t true w)
    (hlo : ∀ k : Fin (s.J+1), i ≤ k → k ≤ w → D.b i.val/(4*r.CL^2) ≤ D.b k.val) :
    let K := I.U + 2*r.CL * I.B 2 * (1+I.B 2)
    MemLp (fun z => readout D i x z.q - (e : Amb s.n)) 2 (E.givenV w (fun _ => e)) ∧
      euclidLp (E.givenV w (fun _ => e)) 2 (fun z => readout D i x z.q - (e : Amb s.n)) ≤
        K * ((1 + (w.val-i.val : ℕ)) * spinNoise (D.b i.val)) := by
  let b := D.b i.val
  have hb : 0 < b := (zero_lt_one.trans_le (I.hH₀.trans hH)).trans_le
    ((clock_bounds hE).2.2.1 i.val (by omega))
  have hCL := hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hb0 : 0 ≤ spinNoise b := by unfold spinNoise; positivity
  have hnoise (k : Fin (s.J+1)) (hik : i ≤ k) (hkw : k ≤ w) :
      spinNoise (D.b k.val) ≤ 2*r.CL*spinNoise b := by
    calc
      spinNoise (D.b k.val) ≤ 2*r.CL / Real.sqrt b :=
        CalCancel.spinNoise_le hCL hb (hlo k hik hkw)
      _ = _ := by simp only [spinNoise, div_eq_mul_inv]
  have hν := dirac_supported w he
  have hU := I.controlled hH hE w (fun _ => e) hν
    (fun p _ => by rw [const_bondLp hE w e he]; unfold spinNoise; positivity) i hiw
  have ht := I.bonds 2 (by norm_num) hH hE w (Measure.dirac (fun _ => e)) hν
  rw [restart_dirac] at ht
  have hstep (k : Fin s.J) (hik : i ≤ k.castSucc) (hkw : k.succ ≤ w) :
      fieldLpLe (E.givenV w (fun _ => e)) 2 (fun z (y : (s.grid hs true k).X) =>
        (z.v k.castSucc y : Amb s.n) - (z.v k.succ ((s.grid hs true k).index y) : Amb s.n))
        ((2*r.CL * I.B 2 * (1+I.B 2))*spinNoise b) := by
    intro y
    have hd := ht.1 k.succ hkw
    rw [const_bondLp hE w e he, mul_zero, add_zero] at hd
    have h := ht.2 k hkw y
    refine ⟨h.1, h.2.trans ?_⟩
    change I.B 2 * (spinNoise (D.b k.succ.val) + _) ≤ _
    have hB := (I.posB 2 (by norm_num)).le
    calc
      _ ≤ I.B 2 * ((1+I.B 2)*spinNoise (D.b k.succ.val)) := by
        rw [add_mul, one_mul]
        exact mul_le_mul_of_nonneg_left (add_le_add_right hd _) hB
      _ ≤ I.B 2 * ((1+I.B 2)*(2*r.CL*spinNoise b)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (hnoise k.succ (hik.trans (Fin.castSucc_le_succ k)) hkw) (by positivity)) hB
      _ = _ := by ring
  obtain ⟨hm, hbound⟩ := constant_readout_close hE hiw x e he hU hstep
  dsimp only
  refine ⟨hm, hbound.trans ?_⟩
  have hN : 0 ≤ ((w.val-i.val : ℕ) : ℝ) := Nat.cast_nonneg _
  have hK : 0 ≤ 2*r.CL * I.B 2 * (1+I.B 2) :=
    mul_nonneg (mul_nonneg (by positivity) (I.posB 2 (by norm_num)).le)
      (by linarith [I.posB 2 (by norm_num)])
  calc
    _ ≤ (I.U + 2*r.CL * I.B 2 * (1+I.B 2)) *
      ((1 + ((w.val-i.val : ℕ) : ℝ)) * spinNoise b) := by
      have h1 := mul_nonneg (mul_nonneg I.posU.le hN) hb0
      have h2 := mul_nonneg hK hb0
      nlinarith only [h1, h2]

/-- Each rank can use its own logarithmic lag. Its polynomial coefficient is
chosen before the other sites and before the reverse start. -/
@[expose] def RankBound (r : Rules) (H : ℝ) (d l m : ℕ) (K₀ M : ℝ) : Prop :=
  ∃ C A : ℝ, 0 < C ∧ 0 < A ∧ ∃ N : ℕ,
    ∀ {s : Schedule} {hs : s.Valid} {D : Chain s hs}, s.H = H →
    ∀ {E : Reference D true}, E.Valid r → ∀ i : Fin (s.J+1), N ≤ depth i →
    ∀ x : s.LevelSite true i, ∃ ρ : ℝ, |ρ| ≤ 3 ∧
    ∀ B : Tensor s.n l →L[ℝ] ℝ, ‖B‖ ≤ K₀ →
    ∀ {t : ℕ}, t+1 ≤ d → ∀ xs : Fin (t+1) → s.LevelSite true i,
      ∀ α : Fin (t+1) → Fin s.n →₀ ℕ, (∑ j, monomialDegree (α j)) ≤ d →
      (∀ j ≠ 0, (D.b i.val)^A ≤ siteDist x (xs j)) →
    ∀ ν : Measure (Level s true (Fin.last s.J)),
      Supported ν (levelSupport D r.t true (Fin.last s.J)) →
    |∫ z, B (matchedTensor (projection s.n l) (normalization s.n l) m ρ
        (readout D i x z.q)) * otherMonomials D i xs α z.q ∂E.fromEnd ν| ≤ C*(D.b i.val)^(-M)

private theorem clm_moment {Ω F : Type*} [MeasurableSpace Ω] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {μ : Measure Ω} (L : F →L[ℝ] ℝ) {f : Ω → F} {p : ℝ≥0}
    (hf : MemLp f (p : ℝ≥0∞) μ) :
    MemLp (fun z => L (f z)) (p : ℝ≥0∞) μ ∧
      euclidLp μ p (fun z => L (f z)) ≤ ‖L‖ * euclidLp μ p f := by
  have h := moment_of_majorant (L.continuous.comp_aestronglyMeasurable hf.aestronglyMeasurable)
    (hf.norm.const_mul ‖L‖) (fun z => L.le_opNorm (f z))
  refine ⟨h.1, h.2.trans ?_⟩
  rw [GaussianFreeEnergy.euclidLp_const_mul', abs_of_nonneg (norm_nonneg _)]
  simp only [euclidLp, eLpNorm_norm _ hf.aestronglyMeasurable, le_refl]

theorem rank_bound (I : Inputs r) (hr : r.Valid) {H : ℝ} (hH : I.H₀ ≤ H)
    {d l m : ℕ} (hd : 0 < d) (hmd : m+l ≤ d)
    {K₀ M : ℝ} (hK₀ : 0 < K₀) (hM : 0 < M) :
    RankBound r H d l m K₀ M := by
  have hn : 0 < r.n := by have := hr.1; omega
  have hL : 2 ≤ r.L := by have := hr.2.1; omega
  have hCL : 0 < r.CL := hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  let G := |normalization r.n l| * ‖projection r.n l‖
  have hG : 0 ≤ G := mul_nonneg (abs_nonneg _) (norm_nonneg _)
  have hp₂ : (1 : ℝ≥0) ≤ 2*d := by
    have h : (1 : ℝ≥0) ≤ d := by exact_mod_cast hd
    simpa using one_le_mul_of_one_le_of_one_le (by norm_num : (1 : ℝ≥0) ≤ 2) h
  have hp₄ : (1 : ℝ≥0) ≤ 4*d := by
    have h : (1 : ℝ≥0) ≤ d := by exact_mod_cast hd
    simpa using one_le_mul_of_one_le_of_one_le (by norm_num : (1 : ℝ≥0) ≤ 4) h
  let K₂ := (1+I.K (2*d))^d
  let K₄ := (1+I.K (4*d))^d
  have hK₂ : 0 < K₂ := pow_pos (by linarith [I.posK _ hp₂]) _
  have hK₄ : 0 < K₄ := pow_pos (by linarith [I.posK _ hp₄]) _
  let K := 1+4*G*K₄
  let Kf := 1+K₀*K
  let Kg := 1+(d : ℝ)*K₄
  have hK : 0 < K := by dsimp [K]; positivity
  have hKf : 0 < Kf := by dsimp [Kf]; positivity
  have hKg : 0 < Kg := by dsimp [Kg]; positivity
  let Q := r.CL^2
  have hQ : 0 < Q := sq_pos_of_pos hCL
  let Ctest := K * (r.n : ℝ)^l * (I.CA * Q^I.PA * 2^I.PA)
  have hCtest : 0 < Ctest := by
    have := I.posCA
    dsimp [Ctest]
    positivity
  obtain ⟨Dmin, hDmin, hCancel⟩ := I.cancel M hM l K Ctest I.cA I.PA hK hCtest I.poscA
  let Lag := max Dmin 1
  have hLag : 0 < Lag := hDmin.trans_le (le_max_left _ _)
  obtain ⟨b₀, C₁, hb₀, hC₁, hCancel⟩ := hCancel Lag (le_max_left _ _)
  let A := Lag * Real.log r.L + 4
  have hA : 0 < A := by
    have hh : (1 : ℝ) ≤ r.L := by exact_mod_cast (by omega : 1 ≤ r.L)
    exact add_pos_of_nonneg_of_pos (mul_nonneg hLag.le (Real.log_nonneg hh)) (by norm_num)
  obtain ⟨η, hη, hnear⟩ := exists_common_nearness r.n d hn (4*G*K₂)
  let J := I.U + 2*r.CL * I.B 2 * (1+I.B 2)
  have hJ : 0 < J := by
    dsimp [J]
    have hU := I.posU
    have hB := I.posB 2 (by norm_num)
    positivity
  have hsmall : ∀ᶠ b : ℝ in atTop,
      J*((1+(⌈Lag*Real.log b⌉₊ : ℕ))*spinNoise b) ≤ η := by
    have ht := ((tendsto_lag_noise Lag).const_mul J)
    rw [mul_zero] at ht
    filter_upwards [ht.eventually_le_const hη, eventually_ge_atTop 1] with b h hb
    have hn := Nat.ceil_lt_add_one (mul_nonneg hLag.le (Real.log_nonneg hb))
    exact (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (by linarith only [hn])
        (by unfold spinNoise; positivity)) hJ.le).trans h
  obtain ⟨bMin, hbMin⟩ := eventually_atTop.1
    (hsmall.and (eventually_exp_mul_pow_le I.poscC I.PC M))
  obtain ⟨N, hlevels⟩ := lag_levels (I.hH₀.trans hH) hCL hLag
    (bMin := max (max bMin b₀) (max 4 (r.L : ℝ)))
  let Ccov := Kf*Kg*(I.CC * Q^I.PC * (2+(d : ℝ))^I.PC)
  let C := Kg*(K₀*C₁) + Ccov
  have hC : 0 < C := by
    have := I.posCC
    dsimp [C, Ccov]
    positivity
  refine ⟨C, A, hC, hA, N, fun {s hs D} hSH {E} hE i hi x => ?_⟩
  have hHs : I.H₀ ≤ s.H := hSH.symm ▸ hH
  have hnS : s.n = r.n := hE.1.1
  have hLS : s.L = r.L := hE.1.2.1
  have hGeq : |normalization s.n l| * ‖projection s.n l‖ = G :=
    congrArg (fun n => |normalization n l| * ‖projection n l‖) hnS
  obtain ⟨hbm, w, hiw, hw, hdepth, hscale⟩ := hlevels hSH (clock_bounds hE) hi
  obtain ⟨hnoise, hexp⟩ := hbMin _ ((le_max_left _ _).trans ((le_max_left _ _).trans hbm))
  let b := D.b i.val
  have hb4 : 4 ≤ b := (le_max_left _ _).trans ((le_max_right _ _).trans hbm)
  have hbw : 0 ≤ D.b w.val := (zero_le_one.trans (I.hH₀.trans hHs)).trans
    ((clock_bounds hE).2.2.1 w.val (by omega))
  have hP := projection_spec (n := s.n) (by have := hs.1; omega) l
  let e := pole s.n (by have := hs.1; omega)
  have hconst a : (fun _ => a) ∈ levelSupport D r.t true w :=
    CalCancelAnalytic.const_mem_support D r hr hE.1 w a
  have hclose := axis_close I hHs hE hr hiw.le x e (hconst e)
    (fun k hik hkw => (hscale k hik hkw).1)
  have hclose' : euclidLp (E.givenV w (fun _ => e)) 2
      (fun z => readout D i x z.q - (e : Amb s.n)) ≤ η := by
    exact hclose.2.trans (by rw [hw]; exact hnoise)
  have haClose j (hj : j ∈ ({0,m} : Finset ℕ)) :
      ‖radialMean E (projection s.n l) (normalization s.n l) j i w x (fun _ => e) -
        spinHarmonic (projection s.n l) (normalization s.n l) (e : Amb s.n)‖ ≤ 1/2 := by
    have hjd : j+l ≤ d := by
      rcases Finset.mem_insert.mp hj with rfl | hh
      · omega
      · obtain rfl := Finset.mem_singleton.mp hh
        exact hmd
    have := CalScalarBump.givenV_prob hE w (fun _ => e)
    have hmem := input_readout_moment I hHs hE hiw.le (hconst e) hp₂ x
    have hM := matchedTensor_moment (P₀ := projection s.n l) (c₀ := normalization s.n l)
      (p := 2) (by norm_num) hd hjd (ρ := 0) (by norm_num) hmem.1 hmem.2
    simp only [matchedTensor, zero_smul, sub_zero] at hM
    rw [← hnS] at hnear
    have h := hnear (by have := hs.1; omega) l j (by omega) (by omega) hM.1
      (by simpa only [hGeq, K₂] using hM.2) hclose.1 hclose'
    change ‖radialMean E (projection s.n l) (normalization s.n l) j i w x (fun _ => e) -
      radialTensor (projection s.n l) (normalization s.n l) j (e : Amb s.n)‖ ≤ 1/2 at h
    simpa only [radialTensor, show ‖(e : Amb s.n)‖ = 1 by simp, one_pow, one_smul]
      using h
  obtain ⟨ρ, hρ, har⟩ := matched_ratio hr hE (I.support hHs hE) hP x e m hconst haClose
  let F := matchedTensor (projection s.n l) (normalization s.n l) m ρ
  have hmom (k : Fin (s.J+1)) (hik : i ≤ k) (hkw : k ≤ w) (V : Level s true k)
      (hV : V ∈ levelSupport D r.t true k) :
      MemLp (fun z => F (readout D i x z.q)) 4 (E.givenV k V) ∧
      euclidLp (E.givenV k V) 4 (fun z => F (readout D i x z.q)) ≤ K := by
    have := CalScalarBump.givenV_prob hE k V
    have h := input_readout_moment I hHs hE hik hV hp₄ x
    obtain ⟨hm, hb⟩ := matchedTensor_moment (p := 4) (by norm_num) hd hmd hρ h.1 h.2
      (P₀ := projection s.n l) (c₀ := normalization s.n l)
    refine ⟨hm, hb.trans ?_⟩
    rw [hGeq]
    exact le_add_of_nonneg_left zero_le_one
  obtain ⟨child, hchild, hline⟩ := exists_line_children (hs := hs) i x
  have hF := continuous_matchedTensor (P₀ := projection s.n l) (c₀ := normalization s.n l)
    (m := m) (ρ := ρ)
  have hprop := alongLine_propagation (w := w) hE x
    (hF.comp (continuous_readout (D := D) i x)) hchild hline
  have hbd := matchedTensor_testBounds hr hE (I.support hHs hE) hP x m ρ hK I.posCA hQ
    (I.agree hHs hE) (fun k hik hkw => ⟨by
      exact (zero_le_one.trans (I.hH₀.trans hHs)).trans
        ((clock_bounds hE).2.2.1 k.val (by omega)), (hscale k hik hkw).2⟩) hmom
  have hzero y a : alongLine E i x (F ∘ readout D i x) w y (fun _ => a) = 0 := by
    unfold alongLine
    split
    · exact har a
    · rfl
  refine ⟨ρ, hρ, fun B hB t ht xs α hα hsep ν hν => ?_⟩
  have hCeq : K * (s.n : ℝ)^l * (I.CA * Q^I.PA * 2^I.PA) = Ctest := by
    rw [hnS]
  rw [hCeq] at hbd
  have hsmall := hCancel hHs hE i w hiw ((le_max_right _ _).trans ((le_max_left _ _).trans hbm))
    hw child _ hprop hbd hzero _
    (CalScalarBump.end_supported hE ν hν w) (fun p hp => end_bond_bound I hHs hE hν hdepth p hp)
  have hf4 (V : Level s true w) (hV : V ∈ levelSupport D r.t true w) :
      MemLp (fun z => B (F (readout D i x z.q))) 4 (E.givenV w V) ∧
      euclidLp (E.givenV w V) 4 (fun z => B (F (readout D i x z.q))) ≤ Kf := by
    obtain ⟨hm, hb⟩ := clm_moment B (hmom w hiw.le le_rfl V hV).1
    exact ⟨hm, hb.trans ((mul_le_mul hB (hmom w hiw.le le_rfl V hV).2
      ENNReal.toReal_nonneg hK₀.le).trans (le_add_of_nonneg_left zero_le_one))⟩
  have hg4 (V : Level s true w) (hV : V ∈ levelSupport D r.t true w) :
      MemLp (fun z => otherMonomials D i xs α z.q) 4 (E.givenV w V) ∧
      euclidLp (E.givenV w V) 4 (fun z => otherMonomials D i xs α z.q) ≤ Kg := by
    obtain ⟨hm, hb⟩ := otherMonomials_moment hd hE xs α hα 4 (by norm_num)
      (fun j => input_readout_moment I hHs hE hiw.le hV hp₄ (xs j))
    exact ⟨hm, hb.trans ((mul_le_mul_of_nonneg_right (by exact_mod_cast ht) hK₄.le).trans
      (le_add_of_nonneg_left zero_le_one))⟩
  have hsep' j hj := separation_from_lag hb4 hLag.le hL
    ((le_max_right _ _).trans ((le_max_right _ _).trans hbm))
    (by rw [← hLS, ← hw]; exact fine_dist_le_ancestor hs hiw.le x (xs j) : siteDist x (xs j) ≤
      r.L ^ ⌈Lag * Real.log b⌉₊ *
        (siteDist (Cal.ancestor s true i w x) (Cal.ancestor s true i w (xs j)) + 2))
    (hsep j hj)
  have hres := separated_product hE (I.support hHs hE) hν hiw.le x B hF xs α
    hKf hKg I.posCC I.poscC hQ hbw (hscale w hiw.le le_rfl).2 (I.cov hHs hE)
    (fun j hj => hsep' j hj) hexp hf4 hg4 hsmall
  refine hres.trans ?_
  dsimp only [C, Ccov]
  have hbM : 0 ≤ b^(-M) := Real.rpow_nonneg (by linarith only [hb4]) _
  conv_rhs => rw [add_mul]
  refine add_le_add ?_ ?_
  · rw [mul_assoc Kg, mul_assoc K₀]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hB (mul_nonneg hC₁.le hbM)) hKg.le
  · have hd' : ((t+1 : ℕ) : ℝ) ≤ d := by exact_mod_cast ht
    have hCC := I.posCC
    gcongr

end
end SigmaModel.CalTrace
