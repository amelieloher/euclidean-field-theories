module

public import SigmaModel.Proofs.Loc.ActionDerivative.Ambient
import SigmaModel.Proofs.Loc.ActionDerivative.Base
import SigmaModel.Proofs.Loc.ActionDerivative.RelativeIntegral
import SigmaModel.Proofs.Bg.Gauss.Cutoff.FlatCutoff
import SigmaModel.Proofs.Obs.Law.BlockKernel
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! `LocActionDerivative` (L2740–L2744, L2760).
Only sites touched by the rotation word contribute derivatives at the last observation. -/

public section

namespace SigmaModel

open MeasureTheory LocDerivative

private theorem curve_kernel_smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} (g : StepGrid) (b : ℝ) (s : Lattice → Sph n) (pole : Sph n) (v : E → Amb n)
    (hv : ContDiff ℝ (⊤ : ℕ∞) v) (hnorm : ∀ t, ‖v t‖ = 1) :
    ContDiff ℝ (⊤ : ℕ∞) (fun t => g.blockKernel b (fun k => (s k : Amb n)) (v t)) := by
  have hsel := Bg.SelectorFlatDeriv.proof.2.2.1
  let u := fun k => (s k : Amb n)
  have he t := blockKernel_eq_branches g b pole u (fun k _ => by simp [u]) (v t)
    (hnorm t) hsel
  change ContDiff ℝ (⊤ : ℕ∞) (fun t => g.blockKernel b u (v t))
  simp_rw [he]
  have hs (a : Amb n) :
      ContDiff ℝ (⊤ : ℕ∞) (fun t => Real.exp (b * inner ℝ (v t) a)) :=
    (contDiff_const.mul (hv.inner ℝ contDiff_const)).exp
  exact contDiff_const.mul
    ((contDiff_const.mul (hs _)).add (contDiff_const.mul
      (ContDiff.sum fun k _ => contDiff_const.mul (hs (u k)))))

private theorem transition_jet {n r : ℕ} (hn : 0 < n) (X : TorusChain) (i : ℕ)
    [DecidableEq (X.Grp (i + 1))] {g : StepGrid} {A : ℕ → ℝ} {b B : ℝ}
    (hg : g.IsRegular A) (hb : 1 ≤ b) (hB : 0 ≤ B)
    (w : LocWord (X.Grp (i + 1)) n) (hr : w.length = r)
    (q : Config (X.Grp (i + 1)) n) (s : Config (X.Grp i) n)
    (hflow : ∀ Y, ContDiff ℝ (⊤ : ℕ∞) (fun t => Bg.rotFlow w t (Bg.ambientConfig q) Y) ∧
      (∀ t, ‖Bg.rotFlow w t (Bg.ambientConfig q) Y‖ = 1) ∧
      JetBound r (fun t => Bg.rotFlow w t (Bg.ambientConfig q) Y) 0 1 B) :
    let F := fun t => ambientTransition X g b i (Bg.rotFlow w t (Bg.ambientConfig q),
      Bg.ambientConfig s)
    JetBound r F 0 (F 0) (r * (r.factorial * (B * b))) := by
  classical
  let S := (w.map Prod.fst).toFinset
  let sY (Y : X.Grp (i + 1)) (k : Lattice) := s ((X.per i).siteOf g (X.per (i + 1)) Y k)
  let v (t : Times w.length) := Bg.rotFlow w t (Bg.ambientConfig q)
  let f (Y : X.Grp (i + 1)) (t : Times w.length) :=
    g.blockKernel b (fun k => (sY Y k : Amb n)) (v t Y)
  let D := (r.factorial : ℝ) * (B * b)
  have hd : 0 ≤ D := by positivity
  have hp Y t : 0 < f Y t := blockKernel_pos hn hg _ _ _
  have hjet Y : JetBound r (f Y) 0 (f Y 0) D :=
    output_kernel_jet hn hg hb hB (sY Y) (q Y) _ (hflow Y).1 (hflow Y).2.1 (hflow Y).2.2
  have hs Y : ContDiff ℝ (⊤ : ℕ∞) (f Y) :=
    curve_kernel_smooth g b (sY Y) (q Y) _ (hflow Y).1 (hflow Y).2.1
  let a : ℝ := ∏ Y ∈ Sᶜ, f Y 0
  have ha : 0 ≤ a := Finset.prod_nonneg fun Y _ => (hp Y 0).le
  have he (t : Times w.length) : (∏ Y, f Y t) = a * ∏ Y ∈ S, f Y t := by
    rw [← Finset.prod_compl_mul_prod S]
    congr 1
    exact Finset.prod_congr rfl fun Y hY => by
      have hnS : Y ∉ w.map Prod.fst :=
        fun h => (Finset.mem_compl.mp hY) (List.mem_toFinset.mpr h)
      change g.blockKernel b _ (v t Y) = g.blockKernel b _ (v 0 Y)
      dsimp only [v]
      rw [rotFlow_fixed w t _ Y hnS, rotFlow_fixed w 0 _ Y hnS]
  have hj := (JetBound.prod (s := S) hd (fun Y _ => hs Y)
    (fun Y _ => (hp Y 0).le) fun Y _ => hjet Y).const_smul
      (contDiff_prod fun Y _ => hs Y) a
  change JetBound r (fun t => ∏ Y, f Y t) 0 (∏ Y, f Y 0) (r * D)
  simp_rw [he]
  intro j hjr
  refine (by simpa only [smul_eq_mul, abs_of_nonneg ha] using hj j hjr :
    ‖iteratedFDeriv ℝ j (fun t => a * ∏ Y ∈ S, f Y t) 0‖ ≤ _).trans ?_
  have hc : (S.card : ℝ) ≤ r := by exact_mod_cast (touched_card w).trans_eq hr
  gcongr
  exact mul_nonneg ha (Finset.prod_nonneg fun Y _ => (hp Y 0).le)

private theorem transition_flow_smooth {n : ℕ} (hBlock : BlockKernel.Stmt) (hn : 2 ≤ n)
    (X : TorusChain) (i : ℕ) [DecidableEq (X.Grp (i + 1))]
    {g : StepGrid} {A : ℕ → ℝ} {b : ℝ} (hg : g.IsRegular A) (hb : 0 < b)
    (w : LocWord (X.Grp (i + 1)) n) (q : Config (X.Grp (i + 1)) n) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : Times w.length × (X.Grp i → Amb n) =>
      ambientTransition X g b i (Bg.rotFlow w p.1 (Bg.ambientConfig q), p.2)) := by
  have hv : ContDiff ℝ (⊤ : ℕ∞) (fun t => Bg.rotFlow w t (Bg.ambientConfig q)) :=
    (rotFlow_smooth w).comp (contDiff_prodMk_left (Bg.ambientConfig q))
  exact (ambientTransition_smooth X hBlock hn hg hb i).comp
    ((hv.comp contDiff_fst).prodMk contDiff_snd)

private theorem observed_jet {n r : ℕ} (hBlock : BlockKernel.Stmt) (hn : 2 ≤ n)
    (X : TorusChain) (g : ℕ → StepGrid) (b : ℕ → ℝ) (β : ℝ) (A : ℕ → ℝ) (i : ℕ)
    [DecidableEq (X.Grp (i + 1))]
    (hsteps : ∀ k ≤ i, (g k).IsRegular A ∧ 1 ≤ b k) {B : ℝ} (hB : 0 ≤ B)
    (w : LocWord (X.Grp (i + 1)) n) (hr : w.length = r)
    (q : Config (X.Grp (i + 1)) n)
    (hflow : ∀ Y, ContDiff ℝ (⊤ : ℕ∞) (fun t => Bg.rotFlow w t (Bg.ambientConfig q) Y) ∧
      (∀ t, ‖Bg.rotFlow w t (Bg.ambientConfig q) Y‖ = 1) ∧
      JetBound r (fun t => Bg.rotFlow w t (Bg.ambientConfig q) Y) 0 1 B) :
    let F := fun t => ambientDensity X g b β (i + 1) (Bg.rotFlow w t (Bg.ambientConfig q))
    JetBound r F 0 (F 0) (r * (r.factorial * (B * b i))) := by
  classical
  have hn₀ : 0 < n := by omega
  let _ := isProbabilityMeasure_sphUnif hn₀
  let μ := productUnif (X.Grp i) n
  have : IsProbabilityMeasure μ := by unfold μ productUnif; infer_instance
  let f (p : Times w.length × (X.Grp i → Amb n)) :=
    ambientTransition X (g i) (b i) i (Bg.rotFlow w p.1 (Bg.ambientConfig q), p.2)
  let D := (r : ℝ) * (r.factorial * (B * b i))
  obtain ⟨hreg, hb⟩ := hsteps i le_rfl
  have hf : ContDiff ℝ (⊤ : ℕ∞) f :=
    transition_flow_smooth hBlock hn X i hreg (by linarith) w q
  obtain ⟨hs, hp⟩ := ambientDensity_smooth_pos X hBlock hn g b β A i
    (fun k hk => ⟨(hsteps k hk.le).1, by linarith [(hsteps k hk.le).2]⟩)
  have hrel (z : Config (X.Grp i) n) :
      JetBound r (fun t => f (t, Bg.ambientConfig z)) 0 (f (0, Bg.ambientConfig z)) D :=
    transition_jet hn₀ X i hreg hb hB w hr q z hflow
  exact compact_integral_weighted_relative μ hf hs ambientConfig_continuous
    (fun z => (hp _).le) hrel

private theorem locActionDerivative_aux (hBlock : BlockKernel.Stmt) :
    LocActionDerivative.Stmt := by
  classical
  intro n hn A Q hQ r hr₁
  obtain ⟨B, hB, hflow⟩ := flow_jet n r
  obtain ⟨L, hL, hlog⟩ := log_jet_constant r
  let K : ℝ := r.factorial * (4 * r * (2 * B) * Q)
  have hK : 0 < K := by
    have hr₀ : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
    dsimp [K]
    positivity
  refine ⟨L * K ^ r, by positivity, ?_⟩
  intro g X b β J _ hβ hb hreg i hi w hr hw
  have hn₂ : 2 ≤ n := by omega
  have hZ := partition_pos X (n := n) (by omega : 0 < n) β
  obtain ⟨hs, hp⟩ := ambientDensity_smooth_pos X hBlock hn₂ g b β A i
    (fun k hk => ⟨(hreg k (hk.trans_le hi)).1, by linarith [hb k (hk.le.trans hi)]⟩)
  let f := ambientDensity (n := n) X g b β i
  let Z := periodPartition (X.per 0).proj n β
  let F := fun v => -(Real.log (f v / Z))
  have hF : ContDiff ℝ (⊤ : ℕ∞) F := by
    apply ContDiff.neg
    apply contDiff_iff_contDiffAt.mpr
    intro v
    have hdiv : ContDiff ℝ (⊤ : ℕ∞) (fun v => f v / Z) := hs.div_const Z
    change ContDiffAt ℝ (⊤ : ℕ∞) (Real.log ∘ fun v => f v / Z) v
    exact (Real.contDiffAt_log.mpr (div_pos (hp v) hZ).ne').comp v hdiv.contDiffAt
  have hf_eq (q : Config (X.Grp i) n) :
      X.locAction g b β i q = F (Bg.ambientConfig q) := by
    simp only [TorusChain.locAction, TorusChain.locDensity, F, f, Z, ambientDensity_eq]
  have hrot : ∀ q : Config (X.Grp i) n,
      (fun t => X.locAction g b β i (locSpinFlow w t q)) =
        fun t => F (Bg.rotFlow w t (Bg.ambientConfig q)) := by
    intro q
    funext t
    rw [hf_eq, ambient_locSpinFlow w hw]
  let JF (z : Times w.length × (X.Grp i → Amb n)) := F (Bg.rotFlow w z.1 z.2)
  have hJF : ContDiff ℝ (⊤ : ℕ∞) JF := hF.comp (rotFlow_smooth w)
  have hc := (continuous_section_jet hJF ambientConfig_continuous w.length).comp
    ((continuous_const (y := (0 : Times w.length))).prodMk continuous_id)
  have hm : Measurable (locWordDeriv w (X.locAction g b β i)) := by
    have he : locWordDeriv w (X.locAction g b β i) = fun q : Config (X.Grp i) n =>
        iteratedFDeriv ℝ w.length (fun t => JF (t, Bg.ambientConfig q)) 0
          (fun j => Pi.single j 1) := by
      funext q
      rw [locWordDeriv, hrot]
    rw [he]
    let eval := ContinuousMultilinearMap.apply ℝ (fun _ : Fin w.length => Times w.length) ℝ
      (fun j => Pi.single j 1)
    exact (eval.continuous.comp hc).measurable
  refine ⟨hm, fun q => ⟨by rw [hrot]; exact hJF.comp (contDiff_id.prodMk contDiff_const), ?_⟩⟩
  let v (t : Times w.length) := Bg.rotFlow w t (Bg.ambientConfig q)
  let d := fun t => f (v t) / Z
  have hd : ContDiff ℝ (⊤ : ℕ∞) d :=
    (hs.comp ((rotFlow_smooth w).comp (contDiff_id.prodMk contDiff_const))).div_const Z
  have hpos t : 0 < d t := div_pos (hp _) hZ
  have hraw : JetBound r (fun t => f (v t)) 0 (f (v 0)) (K * b i) := by
    cases i with
    | zero =>
      have hb₀ := hb 0 (Nat.zero_le _)
      have hβ₁ : 1 ≤ β := hβ ▸ hb₀
      have hbase := base_density_jet n r B hB hflow (X.per 0).proj β hβ₁ w hr hw q
      intro j hj
      refine (hbase j hj).trans ?_
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      apply pow_le_pow_left₀ (by positivity)
      rw [← hβ]
      dsimp [K]
      calc
        (r.factorial : ℝ) * (4 * r * (2 * B) * b 0)
            ≤ r.factorial * (4 * r * (2 * B) * b 0) * Q :=
          le_mul_of_one_le_right (by positivity) hQ
        _ = _ := by ring
    | succ i =>
      have hbi := hb (i + 1) hi
      have hb₀ := hb i (Nat.le_of_succ_le hi)
      have hsteps k (hk : k ≤ i) : (g k).IsRegular A ∧ 1 ≤ b k :=
        ⟨(hreg k (by omega)).1, hb k (by omega)⟩
      have hstep := observed_jet hBlock hn₂ X g b β A i hsteps (by linarith) w hr q
        (hflow w hr hw q)
      intro j hj
      refine (hstep j hj).trans ?_
      apply mul_le_mul_of_nonneg_left _ (hp _).le
      apply pow_le_pow_left₀ (by positivity)
      have hcomp := (hreg i (by omega)).2
      have hineq : (r : ℝ) * (r.factorial * (B * b i)) ≤
          (r : ℝ) * (r.factorial * (B * (Q * b (i + 1)))) := by gcongr
      apply hineq.trans
      dsimp [K]
      have hg : (r : ℝ) * (r.factorial * (B * (Q * b (i + 1)))) =
          r.factorial * (r * B * Q) * b (i + 1) := by ring
      rw [hg]
      have hm : (r : ℝ) * B * Q ≤ 4 * r * (2 * B) * Q := by
        calc _ ≤ (8 : ℝ) * ((r : ℝ) * B * Q) :=
               le_mul_of_one_le_left (by positivity) (by norm_num)
             _ = _ := by ring
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm (by positivity))
        (by positivity)
  have hjet : JetBound r d 0 (d 0) (K * b i) := by
    have hZ₀ : 0 < Z := hZ
    simpa only [d, div_eq_inv_mul, smul_eq_mul, abs_of_pos (inv_pos.mpr hZ₀)] using
      hraw.const_smul (hs.comp ((rotFlow_smooth w).comp
        (contDiff_id.prodMk contDiff_const))) Z⁻¹
  have hbound := hlog d 0 (K * b i) hd hpos hjet r le_rfl hr₁
  rw [locWordDeriv, hrot]
  have hnorm : ‖iteratedFDeriv ℝ w.length (fun t => F (v t)) 0‖ =
      ‖iteratedFDeriv ℝ r (fun t => Real.log (d t)) 0‖ := by
    change ‖iteratedFDeriv ℝ w.length (-(fun t => Real.log (d t))) 0‖ = _
    rw [iteratedFDeriv_neg_apply, norm_neg]
    exact congrArg (fun j => ‖iteratedFDeriv ℝ j (fun t => Real.log (d t))
      (0 : Times w.length)‖) hr
  have htest : ‖(fun j : Fin w.length => (Pi.single j (1 : ℝ) : Times w.length))‖ ≤ 1 :=
    (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j => by rw [Pi.norm_single, norm_one]
  refine (ContinuousMultilinearMap.unit_le_opNorm
    (iteratedFDeriv ℝ w.length (fun t => F (v t)) 0) htest).trans ?_
  rw [hnorm]
  exact hbound.trans_eq (by rw [mul_pow]; ring)

/-- Derivatives of the normalized action on a compatible history (L2742, L2760). -/
theorem LocActionDerivative.proof : LocActionDerivative.Stmt :=
  locActionDerivative_aux BlockKernel.proof

end SigmaModel
