module

public import SigmaModel.Statements.Cal.EntropySteps
public import SigmaModel.Statements.Cal.Assembly
public import SigmaModel.Proofs.Cal.RestrictedCoupling.AppendLaw
public import SigmaModel.Proofs.Cal.EntropyForward.OneColour
public import SigmaModel.Proofs.Cal.EntropyForward.Colouring
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# `CalEntropyForward`, P2:L4728–4735 and L4780–4793

The forward half of `l.cal.entropy`, from `CalRestrictedForward`. The windows are coloured so
that the enlargements in one colour are disjoint. In each colour the restricted outputs of one
selection are compared with the full ones by `ColourData.bound`, and the colours are summed.
The radii below the threshold of the restricted coupling are covered by the constant `C`.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal

namespace SigmaModel.CalEntropyForward

open Compact Stiff Cal

variable {s : Schedule} {hs : s.Valid} {D : Chain s hs} {E : Reference D true}

/-- The forward transitions have measurable ends, a Markov reference kernel, and their coarser
level is the target. -/
private theorem forward_facts {r : Cal.Rules} (hE : E.Valid r) (tr : Transition s)
    (htr : tr.isForward) :
    Measurable (tr.input E) ∧ Measurable (tr.result E) ∧ IsMarkovKernel (tr.kernel E) ∧
      tr.coarse = tr.target := by
  obtain ⟨-, -, ⟨cK, -, hS⟩, hM, -⟩ := hE
  obtain ⟨-, -, -, -, -, hobs, hgiven, -⟩ := hM
  have hv (j : Fin (s.J+1)) : Measurable (Run.v (s := s) (ref := true) j) :=
    (measurable_pi_apply j).comp (measurable_snd.comp measurable_fst)
  have hout (j : Fin (s.J+1)) :
      Measurable (output (R := s.sideAt true j) (K := s.mesh) E.samplers) :=
    CalRestrictedCoupling.measurable_samplerOutput hs.2.2.2.1 hS
  cases tr with
  | backward i => exact htr.elim
  | forward i =>
    refine ⟨hv _, hv _, ?_, max_eq_right i.castSucc_le_succ⟩
    change IsMarkovKernel ((E.givenV i.castSucc).map (Run.v i.succ))
    have := hgiven i.castSucc
    exact Kernel.IsMarkovKernel.map _ (hv _)
  | append i undo =>
    cases undo with
    | true => exact htr.elim
    | false =>
      refine ⟨hv _, (hout i).comp ((measurable_pi_apply i).comp
        (measurable_snd.comp measurable_snd)), ?_, max_self i⟩
      change IsMarkovKernel ((E.observe i).map (output (K := s.mesh) E.samplers))
      have := hobs i
      exact Kernel.IsMarkovKernel.map _ (hout i)
  | terminal undo =>
    cases undo with
    | true => exact htr.elim
    | false =>
      refine ⟨hv _, (hout _).comp (measurable_fst.comp measurable_snd), ?_, max_self _⟩
      change IsMarkovKernel
        ((E.observe (Fin.last s.J)).map (output (K := s.mesh) E.samplers))
      have := hobs (Fin.last s.J)
      exact Kernel.IsMarkovKernel.map _ (hout _)

/-- Enlargements which are disjoint at a level stay so at the same level named otherwise. -/
private theorem disjoint_images (i c : Fin (s.J+1)) (hc : c = i)
    [NeZero (s.sideAt true c)] [NeZero (s.sideAt true i)]
    (A B : Finset (s.LevelSite true i)) (radius : ℕ)
    (h : Disjoint (Compact.neighbourhood A radius) (Compact.neighbourhood B radius)) :
    Disjoint (Compact.neighbourhood (A.image (Cal.ancestor s true i c)) radius)
      (Compact.neighbourhood (B.image (Cal.ancestor s true i c)) radius) := by
  subst hc
  have h0 : Cal.ancestor s true c c = id :=
    funext fun x => CalRestrictedLipschitz.ancestor_self s true c x
  rwa [h0, Finset.image_id, Finset.image_id]

/-- The colours are summed. -/
private theorem sum_colours {m N : ℕ} (colour : Fin m → Fin N) (d : Fin m → ℝ) {I e : ℝ}
    (hI : 0 ≤ I)
    (h : ∀ col, ∑ a ∈ Finset.univ.filter (fun a => colour a = col), d a ≤
      2 * (I + (Finset.univ.filter fun a => colour a = col).card * e) +
        Real.sqrt ((Finset.univ.filter fun a => colour a = col).card * (I / 2))) :
    ∑ a, d a ≤ 2 * (N * I + m * e) + Real.sqrt (N * (m * (I / 2))) := by
  set n : Fin N → ℕ := fun col => (Finset.univ.filter fun a => colour a = col).card with hn
  have hcard : ∑ col, (n col : ℝ) = m := by
    have h1 := Finset.card_eq_sum_card_fiberwise (s := Finset.univ)
      (t := (Finset.univ : Finset (Fin N))) (f := colour) fun _ _ => Finset.mem_univ _
    rw [Finset.card_univ, Fintype.card_fin] at h1
    exact_mod_cast h1.symm
  have hroot : ∑ col, Real.sqrt (n col * (I / 2)) ≤ Real.sqrt (N * (m * (I / 2))) := by
    refine Real.le_sqrt_of_sq_le (sq_sum_le_card_mul_sum_sq.trans (le_of_eq ?_))
    rw [Finset.card_univ, Fintype.card_fin]
    congr 1
    rw [← hcard, Finset.sum_mul]
    exact Finset.sum_congr rfl fun col _ => Real.sq_sqrt (by positivity)
  rw [← Finset.sum_fiberwise Finset.univ colour d]
  refine (Finset.sum_le_sum fun col _ => h col).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_mul, hcard]
  exact add_le_add le_rfl hroot

/-- The linear term in the entropy is absorbed by the root, the mean being at most one. -/
private theorem absorb {a N x e : ℝ} (hN : 0 ≤ N) (hx : 0 ≤ x) (he : 0 ≤ e) (ha : a ≤ 1)
    (h : a ≤ 2 * N * x + e + Real.sqrt (N * x / 2)) : a ≤ e + Real.sqrt (5 * N * x) := by
  set t := Real.sqrt (N * x) with ht
  have ht0 : 0 ≤ t := Real.sqrt_nonneg _
  have ht2 : t ^ 2 = N * x := Real.sq_sqrt (mul_nonneg hN hx)
  have h5 : 2.23 * t ≤ Real.sqrt (5 * N * x) := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [mul_pow, ht2, mul_assoc]
    exact mul_le_mul_of_nonneg_right (by norm_num) (mul_nonneg hN hx)
  have h2 : Real.sqrt (N * x / 2) ≤ 0.71 * t := by
    refine (Real.sqrt_le_left (by positivity)).mpr ?_
    rw [mul_pow, ht2]
    have := mul_nonneg hN hx
    linarith
  rcases le_or_gt t 0.708 with h1 | h1
  · have h3 : 2 * N * x ≤ 1.416 * t := by
      rw [mul_assoc, ← ht2]
      nlinarith
    linarith
  · linarith

end SigmaModel.CalEntropyForward

namespace SigmaModel

open Compact Stiff Cal CalEntropyForward

/-- `CalEntropyForward`, P2:L4728–4735, from the restricted coupling. -/
theorem CalEntropyForward.proof_of (restricted : CalRestrictedForward.Stmt) :
    CalEntropyForward.Stmt := by
  unfold CalRestrictedForward.Stmt at restricted
  unfold CalEntropyForward.Stmt EntropyPinskerFor
  refine Cal.forLargeRules_mono (fun r hv hr => ?_) restricted
  obtain ⟨H₀, hH₀, hr⟩ := hr
  refine ⟨H₀, hH₀, fun H hH k diam mult => ?_⟩
  obtain ⟨c, hc, s₀, -, hr⟩ := hr H hH k diam mult
  refine ⟨4 + Real.exp (c * s₀), c, by positivity, hc, fun radius _ => ?_⟩
  set N := degreeBound r.L diam mult k (3 * radius) + 1 with hN
  have hNpos : (0 : ℝ) < N := by rw [hN]; positivity
  refine ⟨5 * N, by positivity, ?_⟩
  intro s hs D hsH E hE tr htr hsource htarget m hm A hA Z _ aux haux inp out K hPlaw T hT
    hTP hkl η hη hTlaw cost
  obtain ⟨hinm, houtm, hK0, hcoarse⟩ := forward_facts hE tr htr
  have : IsProbabilityMeasure E.P := hE.2.2.2.1.1
  have hsL : s.L = r.L := hE.1.2.1
  have hinpm : Measurable inp := hinm.prodMk haux
  have : IsProbabilityMeasure (T.map inp) :=
    (Measure.isProbabilityMeasure_map_iff hinpm.aemeasurable).mpr hT
  have hread (a : Fin m) :
      Measurable (restrictField (A a) : Level s true tr.target → Config (A a) s.n) :=
    Measurable.of_eval fun x => measurable_pi_apply x.val
  have : IsMarkovKernel K := by
    change IsMarkovKernel ((tr.kernel E).comap Prod.fst measurable_fst)
    infer_instance
  have hcostm (a : Fin m) : Measurable (cost a) := by
    have : IsMarkovKernel (η.map (restrictField (A a))) :=
      Kernel.IsMarkovKernel.map η (hread a)
    have : IsMarkovKernel (K.map (restrictField (A a))) :=
      Kernel.IsMarkovKernel.map K (hread a)
    exact (ProbConditionalTV.proof _ (Config (A a) s.n) (η.map (restrictField (A a)))
      (K.map (restrictField (A a)))).1
  have hcost1 (a : Fin m) (v) : cost a v ≤ 1 := by
    have : IsMarkovKernel (η.map (restrictField (A a))) :=
      Kernel.IsMarkovKernel.map η (hread a)
    have : IsMarkovKernel (K.map (restrictField (A a))) :=
      Kernel.IsMarkovKernel.map K (hread a)
    exact tv_prob_le_one _ _
  refine ⟨hcostm, ?_⟩
  set d : Fin m → ℝ := fun a => (∫⁻ v, cost a v ∂T.map inp).toReal with hd
  have hd_eq : ∑ a : Fin m, ∫ v, (cost a v).toReal ∂T.map inp = ∑ a, d a :=
    Finset.sum_congr rfl fun a _ => integral_toReal (hcostm a).aemeasurable
      (.of_forall fun v => (hcost1 a v).trans_lt ENNReal.one_lt_top)
  rw [hd_eq]
  have hd1 (a : Fin m) : d a ≤ 1 :=
    ENNReal.toReal_le_of_le_ofReal zero_le_one
      ((lintegral_mono (hcost1 a)).trans (by simp))
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hmean1 : (∑ a, d a) / m ≤ 1 := by
    rw [div_le_one hm']
    simpa using Finset.sum_le_sum (s := Finset.univ) fun a _ => hd1 a
  set I := (klDiv T E.P).toReal with hI
  have hI0 : 0 ≤ I := ENNReal.toReal_nonneg
  rcases lt_or_ge radius s₀ with hsmall | hlarge
  · refine hmean1.trans (le_add_of_le_of_nonneg ?_ (Real.sqrt_nonneg _))
    have h1 : 1 ≤ Real.exp (c * s₀) * Real.exp (-c * radius) := by
      rw [← Real.exp_add]
      refine Real.one_le_exp ?_
      have : (radius : ℝ) ≤ s₀ := by exact_mod_cast hsmall.le
      nlinarith
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
    linarith
  obtain ⟨Cl, -, hcoupling⟩ := hr radius hlarge
  set p := Real.exp (-c * radius) with hp
  have hp0 : 0 ≤ p := (Real.exp_pos _).le
  have hp1 : p ≤ 1 := by
    refine Real.exp_le_one_iff.mpr ?_
    have : (0 : ℝ) ≤ radius := Nat.cast_nonneg _
    nlinarith
  have := s.levelNeZero hs true tr.target
  have := s.levelNeZero hs true (Fin.last s.J)
  have hsL0 : 0 < s.L := by have := hs.2.1; omega
  obtain ⟨colour₀, hcolour₀⟩ := exists_colouring s hsL0 tr.target (diam := diam) (mult := mult)
    (k := k) (radius := 3 * radius) htarget A (fun a => (hA.1 a).2) hA.2
  have hNs : degreeBound s.L diam mult k (3 * radius) + 1 = N := by rw [hsL, hN]
  set colour : Fin m → Fin N := fun a => (colour₀ a).cast hNs with hcolourdef
  have hcolour (a b : Fin m) (hab : a ≠ b) (h : colour a = colour b) :
      Disjoint (Compact.neighbourhood (A a) (3 * radius))
        (Compact.neighbourhood (A b) (3 * radius)) :=
    hcolour₀ a b hab (Fin.cast_injective _ h)
  have hcol (col : Fin N) : ∑ a ∈ Finset.univ.filter (fun a => colour a = col), d a ≤
      2 * (I + (Finset.univ.filter fun a => colour a = col).card * ((Real.exp 1 - 1) * p)) +
        Real.sqrt ((Finset.univ.filter fun a => colour a = col).card * (I / 2)) := by
    set S := Finset.univ.filter fun a => colour a = col with hS
    set e : Fin S.card ≃ S := S.equivFin.symm with he
    set A' : Fin S.card → Finset (s.LevelSite true tr.target) := fun j => A (e j).val with hA'
    have hinj : Function.Injective fun j => (e j).val :=
      Subtype.val_injective.comp e.injective
    have hvalid : tr.windowsValid true A' diam mult := by
      refine ⟨fun j => hA.1 _, fun y => le_trans ?_ (hA.2 y)⟩
      refine Finset.card_le_card_of_injOn (fun j => (e j).val) (fun j hj => ?_) hinj.injOn
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩
    have := s.levelNeZero hs true tr.coarse
    have hdisj : ∀ i j : Fin S.card, i ≠ j →
        Disjoint (Compact.neighbourhood
            ((A' i).image (Cal.ancestor s true tr.target tr.coarse)) (3 * radius))
          (Compact.neighbourhood
            ((A' j).image (Cal.ancestor s true tr.target tr.coarse)) (3 * radius)) := by
      intro i j hij
      refine disjoint_images _ _ hcoarse _ _ _ (hcolour _ _ (fun h => hij (hinj h)) ?_)
      exact (Finset.mem_filter.mp (e i).2).2.trans (Finset.mem_filter.mp (e j).2).2.symm
    obtain ⟨κ, μ, K', hκ, hK', hμ, hfull, hres, hprod, -, hfail, -⟩ :=
      hcoupling s hs D hsH E hE tr htr hsource htarget S.card A' hvalid hdisj
    have hPprob : IsProbabilityMeasure E.P := inferInstance
    let q : ColourData (Run s true) (Level s true tr.source) Z (Level s true tr.target)
        (fun j => Config (A' j) s.n) :=
      { P := E.P, T := T, f := tr.input E, g := aux, h := out, K₀ := tr.kernel E, η := η,
        read := fun j => restrictField (A' j), μ := μ, K' := K', κ := κ, p := p }
    have hq : q.Valid :=
      { probP := hPprob, probT := hT, ac := hTP, kl := hkl, measf := hinm,
        measg := haux, meash := houtm, markovK₀ := hK0, refLaw := hPlaw, markovη := hη,
        newLaw := hTlaw, measread := fun j => hread _, probμ := hμ, full := hfull,
        markovK' := hK', restricted := hres, markovκ := hκ, product := hprod,
        p_nonneg := hp0, p_le_one := hp1,
        fails := fun J => (hfail J).trans_eq (by
          change _ = p ^ J.card
          rw [hp, ← Real.exp_nat_mul]
          congr 1
          ring) }
    have h := ColourData.bound hq
    rw [Fintype.card_fin, mul_assoc (S.card : ℝ)] at h
    refine le_trans (le_of_eq ?_) h
    rw [← Finset.sum_coe_sort S d, ← Equiv.sum_comp e]
  have hsum := sum_colours colour d hI0 hcol
  have he : 0 ≤ Real.exp 1 - 1 := by have := Real.add_one_le_exp (1:ℝ); linarith
  have hmean : (∑ a, d a) / m ≤
      2 * N * (I / m) + 2 * ((Real.exp 1 - 1) * p) + Real.sqrt (N * (I / m) / 2) := by
    refine (div_le_div_of_nonneg_right hsum hm'.le).trans (le_of_eq ?_)
    have h1 : Real.sqrt (N * (m * (I / 2))) / m = Real.sqrt (N * (I / m) / 2) := by
      conv_lhs => rw [← Real.sqrt_sq hm'.le]
      rw [Real.sqrt_sq hm'.le, eq_comm, Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity),
        div_pow, Real.sq_sqrt (by positivity)]
      field_simp
    rw [add_div, h1]
    field_simp
  have h := absorb hNpos.le (div_nonneg hI0 hm'.le)
    (mul_nonneg two_pos.le (mul_nonneg he hp0)) hmean1 hmean
  refine h.trans (add_le_add ?_ (le_of_eq (by rw [mul_div_assoc])))
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ hp0
  have h1 := Real.exp_one_lt_d9
  have h2 := Real.exp_pos (c * s₀)
  linarith

end SigmaModel
