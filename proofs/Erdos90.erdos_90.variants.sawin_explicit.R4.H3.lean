import OMAReductions.R_Erdos90_erdos_90_variants_sawin_explicit_R4
import Mathlib

/-!
# The finite estimate for the 376-prime certificate

The lattice and ideal-family constructions come from the project's R1.H1
and R1.H4 proofs. The former credits @mattdorman (PR 416). The splitting
argument specializes @rautej1's proof to primes 1 mod 4. The ideal tuple
injection is from @KSchonberg (PR 166358). The equal-norm argument adapts
R1.H3.R1.H1, using the whole class group instead of a relative norm kernel.
All sources are pinned by verify_sawin.sh. No analytic residue input is used.
-/
section Lattice

/-! Step H1 of the reduction of Sawin explicit exponent: Sawin Lemma 2 (lattice geometry of unit
distances). H1 is exactly the statement of Erdos90.sawin_lattice_reduction, whose proof was merged
in this repository by mattdorman (PR 416); that proof is reused verbatim below (only its final
theorem is renamed) and applied to the step.
-/


open MeasureTheory
open scoped EuclideanGeometry

section OMASawin

lemma oma_nontrivial_euclid {d : ℕ} (hd : 1 ≤ d) :
    Nontrivial (EuclideanSpace ℝ (Fin (2 * d))) := by
  refine ⟨⟨0, WithLp.toLp 2 (fun _ => (1 : ℝ)), fun h => ?_⟩⟩
  have hi : (0 : ℝ) = 1 := congr_fun (congrArg WithLp.ofLp h) ⟨0, by omega⟩
  norm_num at hi

lemma oma_vol_ball {d : ℕ} (hd : 1 ≤ d) (x : EuclideanSpace ℝ (Fin (2 * d)))
    {r : ℝ} (hr : 0 ≤ r) :
    volume.real (Metric.ball x r) =
      r ^ (2 * d) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin (2 * d))) 1) := by
  have := oma_nontrivial_euclid hd
  rw [← Measure.addHaar_real_closedBall_eq_addHaar_real_ball volume x r,
    Measure.addHaar_real_closedBall volume x hr, finrank_euclideanSpace_fin]

lemma oma_vol_unit_ball_pos (d : ℕ) :
    0 < volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin (2 * d))) 1) := by
  rw [measureReal_def]
  exact ENNReal.toReal_pos
    (ne_of_gt (Metric.measure_ball_pos volume 0 zero_lt_one))
    (ne_of_lt measure_ball_lt_top)

lemma oma_lattice_finset_card_bound {d : ℕ} (hd : 1 ≤ d)
    {Λ : Submodule ℤ (EuclideanSpace ℝ (Fin (2 * d)))}
    {ρ : ℝ} (hρ : 0 < ρ)
    (hΛ : ∀ v : Λ, v ≠ 0 → ρ ≤ ‖(v : EuclideanSpace ℝ (Fin (2 * d)))‖)
    (w : EuclideanSpace ℝ (Fin (2 * d))) {r : ℝ} (hr : 0 < r)
    (T : Finset Λ)
    (hT : ∀ v ∈ T, (v : EuclideanSpace ℝ (Fin (2 * d))) ∈ Metric.ball w r) :
    (T.card : ℝ) ≤ (2 * r / ρ + 1) ^ (2 * d) := by
  let E := EuclideanSpace ℝ (Fin (2 * d))
  have hV1 : 0 < volume.real (Metric.ball (0 : E) 1) := oma_vol_unit_ball_pos d
  have hρ2 : 0 < ρ / 2 := by linarith
  have hdisj : (T : Set Λ).PairwiseDisjoint
      (fun v : Λ => Metric.ball (v : E) (ρ / 2)) := by
    intro v₁ _ v₂ _ hne
    dsimp [Function.onFun]
    apply Metric.ball_disjoint_ball
    have hsub_ne : v₁ - v₂ ≠ 0 := sub_ne_zero.2 hne
    have hnorm := hΛ (v₁ - v₂) hsub_ne
    rw [dist_eq_norm]
    have hcoe : ((v₁ - v₂ : Λ) : E) = (v₁ : E) - (v₂ : E) := rfl
    linarith [hcoe ▸ hnorm]
  have hsub_big : (⋃ v ∈ T, Metric.ball (v : E) (ρ / 2)) ⊆ Metric.ball w (r + ρ / 2) := by
    intro z hz
    simp only [Set.mem_iUnion] at hz
    rcases hz with ⟨v, hvT, hzv⟩
    have hvw : dist (v : E) w < r := Metric.mem_ball.1 (hT v hvT)
    have hzv' : dist z (v : E) < ρ / 2 := Metric.mem_ball.1 hzv
    rw [Metric.mem_ball]
    linarith [dist_triangle z (v : E) w]
  have hmeas_union : volume.real (⋃ v ∈ T, Metric.ball (v : E) (ρ / 2)) =
      ∑ v ∈ T, volume.real (Metric.ball (v : E) (ρ / 2)) := by
    refine measureReal_biUnion_finset hdisj (fun _ _ => measurableSet_ball) ?_
    intro _ _; exact ne_of_lt measure_ball_lt_top
  have hmono : volume.real (⋃ v ∈ T, Metric.ball (v : E) (ρ / 2)) ≤
      volume.real (Metric.ball w (r + ρ / 2)) :=
    measureReal_mono hsub_big (ne_of_lt measure_ball_lt_top)
  rw [hmeas_union, oma_vol_ball hd w (by positivity)] at hmono
  have hsum_eq : (∑ v ∈ T, volume.real (Metric.ball (v : E) (ρ / 2))) =
      (T.card : ℝ) * ((ρ / 2) ^ (2 * d) * volume.real (Metric.ball (0 : E) 1)) := by
    have hconst : ∀ v ∈ T, volume.real (Metric.ball (v : E) (ρ / 2)) =
        (ρ / 2) ^ (2 * d) * volume.real (Metric.ball (0 : E) 1) :=
      fun v _ => oma_vol_ball hd (v : E) (by positivity)
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  rw [hsum_eq] at hmono
  have hpos_denom : 0 < (ρ / 2) ^ (2 * d) * volume.real (Metric.ball (0 : E) 1) := by positivity
  have hle1 : (T.card : ℝ) * ((ρ / 2) ^ (2 * d) * volume.real (Metric.ball (0 : E) 1)) ≤
      (2 * r / ρ + 1) ^ (2 * d) * ((ρ / 2) ^ (2 * d) * volume.real (Metric.ball (0 : E) 1)) := by
    have hbase : r + ρ / 2 = (2 * r / ρ + 1) * (ρ / 2) := by field_simp
    rw [hbase, mul_pow] at hmono
    linarith
  exact le_of_mul_le_mul_right hle1 hpos_denom

lemma oma_lattice_ball_finite {d : ℕ} (hd : 1 ≤ d)
    {Λ : Submodule ℤ (EuclideanSpace ℝ (Fin (2 * d)))}
    {ρ : ℝ} (hρ : 0 < ρ)
    (hΛ : ∀ v : Λ, v ≠ 0 → ρ ≤ ‖(v : EuclideanSpace ℝ (Fin (2 * d)))‖)
    (w : EuclideanSpace ℝ (Fin (2 * d))) {r : ℝ} (hr : 0 < r) :
    {v : Λ | (v : EuclideanSpace ℝ (Fin (2 * d))) ∈ Metric.ball w r}.Finite := by
  by_contra hinf
  have hinf' : {v : Λ | (v : EuclideanSpace ℝ (Fin (2 * d))) ∈ Metric.ball w r}.Infinite := hinf
  set B := (2 * r / ρ + 1) ^ (2 * d)
  have hB_nonneg : 0 ≤ B := by positivity
  obtain ⟨T, hTsub, hTcard⟩ := hinf'.exists_subset_card_eq (Nat.floor B + 1)
  have hle := oma_lattice_finset_card_bound hd hρ hΛ w hr T (fun v hv => hTsub hv)
  have hgt : B < (T.card : ℝ) := by
    rw [hTcard]
    push_cast
    exact Nat.lt_floor_add_one B
  linarith

noncomputable def omaLatBall {d : ℕ} (hd : 1 ≤ d)
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin (2 * d))))
    {ρ : ℝ} (hρ : 0 < ρ)
    (hΛ : ∀ v : Λ, v ≠ 0 → ρ ≤ ‖(v : EuclideanSpace ℝ (Fin (2 * d)))‖)
    (w : EuclideanSpace ℝ (Fin (2 * d))) {r : ℝ} (hr : 0 < r) : Finset Λ :=
  (oma_lattice_ball_finite hd hρ hΛ w hr).toFinset

lemma mem_omaLatBall {d : ℕ} (hd : 1 ≤ d)
    {Λ : Submodule ℤ (EuclideanSpace ℝ (Fin (2 * d)))}
    {ρ : ℝ} (hρ : 0 < ρ)
    (hΛ : ∀ v : Λ, v ≠ 0 → ρ ≤ ‖(v : EuclideanSpace ℝ (Fin (2 * d)))‖)
    {w : EuclideanSpace ℝ (Fin (2 * d))} {r : ℝ} (hr : 0 < r) {v : Λ} :
    v ∈ omaLatBall hd Λ hρ hΛ w hr ↔
      (v : EuclideanSpace ℝ (Fin (2 * d))) ∈ Metric.ball w r := by
  simp [omaLatBall]

lemma oma_ordered_unit_le_two_unitDistNum (U : Finset ℝ²) :
    (U.offDiag.filter (fun p : ℝ² × ℝ² => dist p.1 p.2 = 1)).card ≤
      2 * unitDistNum U := by
  classical
  let F_ord := U.offDiag.filter (fun p : ℝ² × ℝ² => dist p.1 p.2 = 1)
  let F_sym := U.sym2.filter (fun q : Sym2 ℝ² => dist q.out.1 q.out.2 = 1)
  have hsub : F_ord ⊆ F_sym.biUnion (fun q => ({q.out, q.out.swap} : Finset (ℝ² × ℝ²))) := by
    intro p hp
    rcases Finset.mem_filter.1 hp with ⟨hp_off, hp_dist⟩
    rcases Finset.mem_offDiag.1 hp_off with ⟨hp1, hp2, _⟩
    let q : Sym2 ℝ² := s(p.1, p.2)
    have hq_sym2 : q ∈ U.sym2 := by
      rw [Finset.mem_sym2_iff]
      intro a ha
      rcases Sym2.mem_iff.1 ha with rfl | rfl <;> assumption
    have hq_out_eq : s(q.out.1, q.out.2) = s(p.1, p.2) := Quot.out_eq q
    have hcases := Sym2.eq_iff.1 hq_out_eq
    have hq_dist : dist q.out.1 q.out.2 = 1 := by
      rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]; exact hp_dist
      · rw [h1, h2, dist_comm]; exact hp_dist
    have hqF : q ∈ F_sym := Finset.mem_filter.2 ⟨hq_sym2, hq_dist⟩
    refine Finset.mem_biUnion.2 ⟨q, hqF, ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left; exact Prod.ext h1.symm h2.symm
    · right; exact Prod.ext h2.symm h1.symm
  have hcard1 : F_ord.card ≤ (F_sym.biUnion (fun q => ({q.out, q.out.swap} : Finset (ℝ² × ℝ²)))).card :=
    Finset.card_le_card hsub
  have hcard2 : (F_sym.biUnion (fun q => ({q.out, q.out.swap} : Finset (ℝ² × ℝ²)))).card ≤
      ∑ q ∈ F_sym, ({q.out, q.out.swap} : Finset (ℝ² × ℝ²)).card :=
    Finset.card_biUnion_le
  have hcard3 : ∑ q ∈ F_sym, ({q.out, q.out.swap} : Finset (ℝ² × ℝ²)).card ≤ ∑ _q ∈ F_sym, 2 := by
    refine Finset.sum_le_sum fun q _ => ?_
    exact le_trans (Finset.card_insert_le _ _) (by simp)
  have hsym_eq : F_sym.card = unitDistNum U := rfl
  simp only [Finset.sum_const, smul_eq_mul] at hcard3
  dsimp [F_ord] at hcard1
  rw [hsym_eq] at hcard3
  linarith

lemma oma_integrableOn_ind {n : ℕ} {s t : Set (EuclideanSpace ℝ (Fin n))}
    (hs : volume s ≠ ⊤) (ht : MeasurableSet t) :
    IntegrableOn (t.indicator (fun _ => (1 : ℝ))) s volume :=
  (integrableOn_const (C := (1 : ℝ)) hs (by simp)).indicator ht

lemma oma_setIntegral_ball_indicator {n : ℕ} (s t : Set (EuclideanSpace ℝ (Fin n)))
    (ht : MeasurableSet t) :
    ∫ x in s, t.indicator (fun _ => (1 : ℝ)) x = volume.real (s ∩ t) := by
  rw [setIntegral_indicator ht, setIntegral_const, smul_eq_mul, mul_one]

lemma oma_exp_beats_poly {α A B : ℝ} (hα : 0 < α) (hA : 0 ≤ A) (hB : 0 ≤ B) (D : ℕ)
    (hle : ∀ k : ℕ, (1 + α) ^ k ≤ (A * (k : ℝ) + B) ^ D) : False := by
  set C := A * ((D + 1 : ℕ) : ℝ) + B + 1
  have hC_pos : 0 < C := by positivity
  obtain ⟨m_nat, hm_nat⟩ := exists_nat_gt (max 1 ((C / α) ^ D / α))
  have hm_ge1 : (1 : ℝ) < (m_nat : ℝ) := lt_of_le_of_lt (le_max_left _ _) hm_nat
  have hm_pos : 0 < (m_nat : ℝ) := by linarith
  have hm_thresh : (C / α) ^ D / α < (m_nat : ℝ) := lt_of_le_of_lt (le_max_right _ _) hm_nat
  set k := (D + 1) * m_nat
  have hk_cast : (k : ℝ) = ((D + 1 : ℕ) : ℝ) * (m_nat : ℝ) := by dsimp [k]; push_cast; ring
  have h1 := hle k
  have hbern : ((m_nat : ℝ) * α) ^ (D + 1) ≤ (1 + α) ^ k := by
    have hb0 : 1 + (m_nat : ℝ) * α ≤ (1 + α) ^ m_nat :=
      one_add_mul_le_pow (by linarith) m_nat
    have hb1 : (m_nat : ℝ) * α ≤ (1 + α) ^ m_nat := by linarith
    have hpow := pow_le_pow_left₀ (by positivity) hb1 (D + 1)
    rwa [← pow_mul, mul_comm m_nat (D + 1)] at hpow
  have hupper : (A * (k : ℝ) + B) ^ D ≤ (C * (m_nat : ℝ)) ^ D := by
    refine pow_le_pow_left₀ (by positivity) ?_ D
    rw [hk_cast]
    dsimp [C]
    nlinarith
  have hcomb : ((m_nat : ℝ) * α) ^ (D + 1) ≤ (C * (m_nat : ℝ)) ^ D :=
    le_trans hbern (le_trans h1 hupper)
  have hpos_mD : 0 < (m_nat : ℝ) ^ D := by positivity
  have hpos_αD : 0 < α ^ D := by positivity
  have hlhs : ((m_nat : ℝ) * α) ^ (D + 1) = ((m_nat : ℝ) * α) * (α ^ D * (m_nat : ℝ) ^ D) := by
    rw [pow_succ]; ring
  have hrhs : (C * (m_nat : ℝ)) ^ D = C ^ D * (m_nat : ℝ) ^ D := by ring
  rw [hlhs, hrhs] at hcomb
  have hcancel_m : ((m_nat : ℝ) * α) * α ^ D ≤ C ^ D :=
    le_of_mul_le_mul_right (by linarith) hpos_mD
  have hstrict : C ^ D < ((m_nat : ℝ) * α) * α ^ D := by
    have hmul1 : (C / α) ^ D < (m_nat : ℝ) * α := (div_lt_iff₀ hα).1 hm_thresh
    have hmul2 := mul_lt_mul_of_pos_right hmul1 hpos_αD
    rwa [div_pow, div_mul_cancel₀ _ (ne_of_gt hpos_αD)] at hmul2
  linarith

end OMASawin

theorem O1SawinH1.lattice : type_of% @Erdos90.sawin_lattice_reduction := by
  intro d hd R hR Λ ρ hρ hΛ π hπ S hS_norm hS_proj
  classical
  let E := EuclideanSpace ℝ (Fin (2 * d))
  have hRm1 : 0 < R - 1 := by linarith
  have hR_pos : 0 < R := by linarith
  set c := ((1 : ℝ) - 1 / R) ^ (2 * d)
  have hc_eq : c = ((R - 1) / R) ^ (2 * d) := by
    dsimp [c]; congr 1; field_simp
  have hc_pos : 0 < c := by rw [hc_eq]; positivity
  have hexists_w : ∃ w : E,
      1 ≤ (omaLatBall hd Λ hρ hΛ w hR_pos).card ∧
      c * ((omaLatBall hd Λ hρ hΛ w hR_pos).card : ℝ) ≤
        ((omaLatBall hd Λ hρ hΛ w hRm1).card : ℝ) := by
    by_contra hno
    push Not at hno
    set K := Nat.floor ((2 * R / ρ + 1) ^ (2 * d))
    have hcard_le_K : ∀ w : E, (omaLatBall hd Λ hρ hΛ w hR_pos).card ≤ K := by
      intro w
      exact Nat.le_floor (oma_lattice_finset_card_bound hd hρ hΛ w hR_pos _
        (fun v hv => (mem_omaLatBall hd hρ hΛ hR_pos).1 hv))
    have hsub_in : ∀ w : E, omaLatBall hd Λ hρ hΛ w hRm1 ⊆ omaLatBall hd Λ hρ hΛ w hR_pos := by
      intro w v hv
      rw [mem_omaLatBall hd hρ hΛ hRm1] at hv
      rw [mem_omaLatBall hd hρ hΛ hR_pos]
      exact Metric.ball_subset_ball (by linarith) hv
    let P : Finset (ℕ × ℕ) :=
      ((Finset.range (K + 1)) ×ˢ (Finset.Icc 1 K)).filter
        (fun ab : ℕ × ℕ => (ab.1 : ℝ) < c * (ab.2 : ℝ))
    have h0_mem_R : (0 : Λ) ∈ omaLatBall hd Λ hρ hΛ 0 hR_pos := by
      rw [mem_omaLatBall hd hρ hΛ hR_pos]; simp [hR_pos]
    have h0_card_ge1 : 1 ≤ (omaLatBall hd Λ hρ hΛ 0 hR_pos).card :=
      Finset.card_pos.2 ⟨0, h0_mem_R⟩
    have hP_nonempty : P.Nonempty := by
      refine ⟨((omaLatBall hd Λ hρ hΛ 0 hRm1).card, (omaLatBall hd Λ hρ hΛ 0 hR_pos).card), ?_⟩
      refine Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨?_, ?_⟩, hno 0 h0_card_ge1⟩
      · have hle := le_trans (Finset.card_le_card (hsub_in 0)) (hcard_le_K 0)
        exact Finset.mem_range.2 (by omega)
      · exact Finset.mem_Icc.2 ⟨h0_card_ge1, hcard_le_K 0⟩
    let gaps : Finset ℝ := P.image (fun ab : ℕ × ℕ => c * (ab.2 : ℝ) - (ab.1 : ℝ))
    have hgaps_ne : gaps.Nonempty := hP_nonempty.image _
    set ε := gaps.min' hgaps_ne
    have hε_pos : 0 < ε := by
      have hmem_min : ε ∈ gaps := Finset.min'_mem gaps hgaps_ne
      obtain ⟨ab, habP, heq⟩ := Finset.mem_image.1 hmem_min
      have hlt := (Finset.mem_filter.1 habP).2
      linarith
    have hgap_all : ∀ w : E,
        ((omaLatBall hd Λ hρ hΛ w hRm1).card : ℝ) -
          c * ((omaLatBall hd Λ hρ hΛ w hR_pos).card : ℝ) ≤ 0 := by
      intro w
      by_cases h1 : 1 ≤ (omaLatBall hd Λ hρ hΛ w hR_pos).card
      · linarith [hno w h1]
      · have h0b : (omaLatBall hd Λ hρ hΛ w hR_pos).card = 0 := by omega
        have h0a : (omaLatBall hd Λ hρ hΛ w hRm1).card = 0 := by
          have := Finset.card_le_card (hsub_in w); omega
        simp [h0a, h0b]
    have hgap_neg : ∀ w : E, 1 ≤ (omaLatBall hd Λ hρ hΛ w hR_pos).card →
        ((omaLatBall hd Λ hρ hΛ w hRm1).card : ℝ) -
          c * ((omaLatBall hd Λ hρ hΛ w hR_pos).card : ℝ) ≤ -ε := by
      intro w h1
      have habP : ((omaLatBall hd Λ hρ hΛ w hRm1).card, (omaLatBall hd Λ hρ hΛ w hR_pos).card) ∈ P := by
        refine Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨?_, ?_⟩, hno w h1⟩
        · have hle := le_trans (Finset.card_le_card (hsub_in w)) (hcard_le_K w)
          exact Finset.mem_range.2 (by omega)
        · exact Finset.mem_Icc.2 ⟨h1, hcard_le_K w⟩
      have hmem_g : c * ((omaLatBall hd Λ hρ hΛ w hR_pos).card : ℝ) -
          ((omaLatBall hd Λ hρ hΛ w hRm1).card : ℝ) ∈ gaps :=
        Finset.mem_image.2 ⟨_, habP, rfl⟩
      have hle_min := Finset.min'_le gaps _ hmem_g
      linarith
    set δ := min (R / 2) (ρ / 2)
    have hδ_pos : 0 < δ := by positivity
    have hV1 : 0 < volume.real (Metric.ball (0 : E) 1) := oma_vol_unit_ball_pos d
    set α := ε * δ ^ (2 * d) / (R - 1) ^ (2 * d)
    have hα_pos : 0 < α := by positivity
    have hstep : ∀ {r_in : ℝ} (hr_in : 0 < r_in),
        (1 + α) * ((omaLatBall hd Λ hρ hΛ 0 hr_in).card : ℝ) ≤
          ((omaLatBall hd Λ hρ hΛ 0 (by linarith : 0 < r_in + 2 * R)).card : ℝ) := by
      intro r_in hr_in
      set M := r_in + R
      have hM_pos : 0 < M := by linarith
      have hr_out : 0 < r_in + 2 * R := by linarith
      let G_in := omaLatBall hd Λ hρ hΛ 0 hr_in
      let G_out := omaLatBall hd Λ hρ hΛ 0 hr_out
      have hGin_sub : G_in ⊆ G_out := by
        intro v hv
        rw [mem_omaLatBall hd hρ hΛ hr_in] at hv
        rw [mem_omaLatBall hd hρ hΛ hr_out]
        exact Metric.ball_subset_ball (by linarith) hv
      let BM : Set E := Metric.ball 0 M
      have hBM_meas : MeasurableSet BM := measurableSet_ball
      have hBM_fin : volume BM ≠ ⊤ := ne_of_lt measure_ball_lt_top
      let term : Λ → E → ℝ := fun v w =>
        (Metric.ball (v : E) (R - 1)).indicator (fun _ => (1 : ℝ)) w -
          c * (Metric.ball (v : E) R).indicator (fun _ => (1 : ℝ)) w
      have hterm_int : ∀ v ∈ G_out, IntegrableOn (term v) BM volume := by
        intro v _
        exact (oma_integrableOn_ind hBM_fin measurableSet_ball).sub
          ((oma_integrableOn_ind hBM_fin measurableSet_ball).const_mul c)
      have hpointwise_eq : ∀ w ∈ BM,
          (∑ v ∈ G_out, term v w) =
            ((omaLatBall hd Λ hρ hΛ w hRm1).card : ℝ) -
              c * ((omaLatBall hd Λ hρ hΛ w hR_pos).card : ℝ) := by
        intro w hw
        have hcount : ∀ (r : ℝ) (hr : 0 < r), r ≤ R →
            (∑ v ∈ G_out, (Metric.ball (v : E) r).indicator (fun _ => (1 : ℝ)) w) =
              ((omaLatBall hd Λ hρ hΛ w hr).card : ℝ) := by
          intro r hr hrR
          have hsub_w : omaLatBall hd Λ hρ hΛ w hr ⊆ G_out := by
            intro v hv
            rw [mem_omaLatBall hd hρ hΛ hr] at hv
            rw [mem_omaLatBall hd hρ hΛ hr_out]
            have hvw : dist (v : E) w < r := Metric.mem_ball.1 hv
            have hw0 : dist w 0 < M := Metric.mem_ball.1 hw
            rw [Metric.mem_ball]
            linarith [dist_triangle (v : E) w 0]
          rw [← Finset.sum_subset hsub_w]
          · have h1 : ∀ v ∈ omaLatBall hd Λ hρ hΛ w hr,
                (Metric.ball (v : E) r).indicator (fun _ => (1 : ℝ)) w = 1 := by
              intro v hv
              have hv_ball : w ∈ Metric.ball (v : E) r := by
                rw [Metric.mem_ball, dist_comm]
                exact Metric.mem_ball.1 ((mem_omaLatBall hd hρ hΛ hr).1 hv)
              exact Set.indicator_of_mem hv_ball _
            rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
          · intro v _ hv_not
            have hw_not : w ∉ Metric.ball (v : E) r := by
              intro hw_in
              apply hv_not
              rw [mem_omaLatBall hd hρ hΛ hr, Metric.mem_ball, dist_comm]
              exact Metric.mem_ball.1 hw_in
            exact Set.indicator_of_notMem hw_not _
        dsimp [term]
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum,
          hcount (R - 1) hRm1 (by linarith), hcount R hR_pos (le_refl R)]
      let Uδ : Set E := ⋃ v ∈ G_in, Metric.ball (v : E) δ
      have hUδ_meas : MeasurableSet Uδ :=
        Finset.measurableSet_biUnion G_in (fun _ _ => measurableSet_ball)
      have hUδ_sub : Uδ ⊆ BM := by
        intro w hw
        simp only [Uδ, Set.mem_iUnion] at hw
        rcases hw with ⟨v, hv_in, hw_v⟩
        have hv0 : dist (v : E) 0 < r_in :=
          Metric.mem_ball.1 ((mem_omaLatBall hd hρ hΛ hr_in).1 hv_in)
        have hwv : dist w (v : E) < δ := Metric.mem_ball.1 hw_v
        have hδR : δ ≤ R / 2 := min_le_left _ _
        rw [Metric.mem_ball]
        linarith [dist_triangle w (v : E) 0]
      have hpointwise_upper : ∀ w ∈ BM,
          (∑ v ∈ G_out, term v w) ≤ -ε * Uδ.indicator (fun _ => (1 : ℝ)) w := by
        intro w hw
        rw [hpointwise_eq w hw]
        by_cases hwU : w ∈ Uδ
        · rw [Set.indicator_of_mem hwU, mul_one]
          simp only [Uδ, Set.mem_iUnion] at hwU
          rcases hwU with ⟨v, _, hw_v⟩
          have hv_mem : v ∈ omaLatBall hd Λ hρ hΛ w hR_pos := by
            rw [mem_omaLatBall hd hρ hΛ hR_pos, Metric.mem_ball, dist_comm]
            have hwv : dist w (v : E) < δ := Metric.mem_ball.1 hw_v
            have hδR : δ ≤ R / 2 := min_le_left _ _
            linarith
          exact hgap_neg w (Finset.card_pos.2 ⟨v, hv_mem⟩)
        · rw [Set.indicator_of_notMem hwU, mul_zero]
          exact hgap_all w
      have hint_lhs : IntegrableOn (fun w => ∑ v ∈ G_out, term v w) BM volume :=
        integrable_finsetSum G_out hterm_int
      have hint_rhs : IntegrableOn (fun w => -ε * Uδ.indicator (fun _ => (1 : ℝ)) w) BM volume :=
        (oma_integrableOn_ind hBM_fin hUδ_meas).const_mul (-ε)
      have hint_le := setIntegral_mono_on hint_lhs hint_rhs hBM_meas hpointwise_upper
      have hint_rhs_eval : (∫ w in BM, -ε * Uδ.indicator (fun _ => (1 : ℝ)) w) =
          -(ε * δ ^ (2 * d) * volume.real (Metric.ball (0 : E) 1)) * (G_in.card : ℝ) := by
        rw [MeasureTheory.integral_const_mul, oma_setIntegral_ball_indicator BM Uδ hUδ_meas,
          Set.inter_eq_right.2 hUδ_sub]
        have hdisj : (G_in : Set Λ).PairwiseDisjoint (fun v : Λ => Metric.ball (v : E) δ) := by
          intro v₁ _ v₂ _ hne
          dsimp [Function.onFun]
          apply Metric.ball_disjoint_ball
          have hnorm := hΛ (v₁ - v₂) (sub_ne_zero.2 hne)
          have hδρ : δ ≤ ρ / 2 := min_le_right _ _
          rw [dist_eq_norm]
          have hcoe : ((v₁ - v₂ : Λ) : E) = (v₁ : E) - (v₂ : E) := rfl
          linarith [hcoe ▸ hnorm]
        have hvol_Uδ : volume.real Uδ =
            (G_in.card : ℝ) * (δ ^ (2 * d) * volume.real (Metric.ball (0 : E) 1)) := by
          rw [measureReal_biUnion_finset hdisj (fun _ _ => measurableSet_ball)
            (fun _ _ => ne_of_lt measure_ball_lt_top)]
          have hc_vol : ∀ v ∈ G_in, volume.real (Metric.ball (v : E) δ) =
              δ ^ (2 * d) * volume.real (Metric.ball (0 : E) 1) :=
            fun v _ => oma_vol_ball hd (v : E) (le_of_lt hδ_pos)
          rw [Finset.sum_congr rfl hc_vol, Finset.sum_const, nsmul_eq_mul]
        rw [hvol_Uδ]; ring
      have hint_lhs_eval : -((R - 1) ^ (2 * d) * volume.real (Metric.ball (0 : E) 1)) *
            ((G_out.card : ℝ) - (G_in.card : ℝ)) ≤
          (∫ w in BM, ∑ v ∈ G_out, term v w) := by
        rw [MeasureTheory.integral_finsetSum G_out hterm_int]
        have hterm_val : ∀ v ∈ G_out,
            (∫ w in BM, term v w) =
              volume.real (BM ∩ Metric.ball (v : E) (R - 1)) -
                c * volume.real (BM ∩ Metric.ball (v : E) R) := by
          intro v _
          dsimp [term]
          have hi1 : Integrable ((Metric.ball (v : E) (R - 1)).indicator (fun _ => (1 : ℝ)))
              (volume.restrict BM) := oma_integrableOn_ind hBM_fin measurableSet_ball
          have hi2 : Integrable (fun w => c * (Metric.ball (v : E) R).indicator (fun _ => (1 : ℝ)) w)
              (volume.restrict BM) := (oma_integrableOn_ind hBM_fin measurableSet_ball).const_mul c
          rw [MeasureTheory.integral_sub hi1 hi2,
            MeasureTheory.integral_const_mul,
            oma_setIntegral_ball_indicator BM _ measurableSet_ball,
            oma_setIntegral_ball_indicator BM _ measurableSet_ball]
        rw [Finset.sum_congr rfl hterm_val, ← Finset.sum_sdiff hGin_sub]
        have h_in_zero : ∀ v ∈ G_in,
            volume.real (BM ∩ Metric.ball (v : E) (R - 1)) -
              c * volume.real (BM ∩ Metric.ball (v : E) R) = 0 := by
          intro v hv
          have hv0 : dist (v : E) 0 < r_in :=
            Metric.mem_ball.1 ((mem_omaLatBall hd hρ hΛ hr_in).1 hv)
          have hsubR : Metric.ball (v : E) R ⊆ BM := by
            intro z hz
            have hzv : dist z (v : E) < R := Metric.mem_ball.1 hz
            rw [Metric.mem_ball]
            linarith [dist_triangle z (v : E) 0]
          have hsubRm1 : Metric.ball (v : E) (R - 1) ⊆ BM :=
            Set.Subset.trans (Metric.ball_subset_ball (by linarith)) hsubR
          have hne_Rpow : R ^ (2 * d) ≠ 0 := ne_of_gt (pow_pos hR_pos (2 * d))
          rw [Set.inter_eq_right.2 hsubRm1, Set.inter_eq_right.2 hsubR,
            oma_vol_ball hd (v : E) (le_of_lt hRm1), oma_vol_ball hd (v : E) (le_of_lt hR_pos),
            hc_eq, div_pow]
          calc (R - 1) ^ (2 * d) * volume.real (Metric.ball (0 : E) 1) -
                (R - 1) ^ (2 * d) / R ^ (2 * d) * (R ^ (2 * d) * volume.real (Metric.ball (0 : E) 1))
            _ = (R - 1) ^ (2 * d) * volume.real (Metric.ball (0 : E) 1) -
                ((R - 1) ^ (2 * d) / R ^ (2 * d) * R ^ (2 * d)) * volume.real (Metric.ball (0 : E) 1) := by ring
            _ = 0 := by rw [div_mul_cancel₀ _ hne_Rpow, sub_self]
        rw [Finset.sum_congr rfl h_in_zero, Finset.sum_const_zero, add_zero]
        have h_bd_low : ∀ v ∈ G_out \ G_in,
            -((R - 1) ^ (2 * d) * volume.real (Metric.ball (0 : E) 1)) ≤
              volume.real (BM ∩ Metric.ball (v : E) (R - 1)) -
                c * volume.real (BM ∩ Metric.ball (v : E) R) := by
          intro v _
          have hnonneg : 0 ≤ volume.real (BM ∩ Metric.ball (v : E) (R - 1)) := measureReal_nonneg
          have hle_R : volume.real (BM ∩ Metric.ball (v : E) R) ≤
              (R ^ (2 * d)) * volume.real (Metric.ball (0 : E) 1) := by
            rw [← oma_vol_ball hd (v : E) (le_of_lt hR_pos)]
            exact measureReal_mono Set.inter_subset_right (ne_of_lt measure_ball_lt_top)
          have hcR : c * ((R ^ (2 * d)) * volume.real (Metric.ball (0 : E) 1)) =
              (R - 1) ^ (2 * d) * volume.real (Metric.ball (0 : E) 1) := by
            rw [hc_eq, div_pow]
            field_simp [ne_of_gt (pow_pos hR_pos (2 * d))]
          nlinarith [mul_le_mul_of_nonneg_left hle_R (le_of_lt hc_pos)]
        have hsum_low := Finset.sum_le_sum h_bd_low
        simp only [Finset.sum_const, nsmul_eq_mul] at hsum_low
        have hsdiff_card : ((G_out \ G_in).card : ℝ) = (G_out.card : ℝ) - (G_in.card : ℝ) := by
          have hsd : (G_out \ G_in).card = G_out.card - G_in.card := by
            rw [Finset.card_sdiff, Finset.inter_eq_left.2 hGin_sub]
          rw [hsd, Nat.cast_sub (Finset.card_le_card hGin_sub)]
        rw [hsdiff_card, mul_comm] at hsum_low
        exact hsum_low
      rw [hint_rhs_eval] at hint_le
      have hcomb := le_trans hint_lhs_eval hint_le
      have hdiv : ε * δ ^ (2 * d) * (G_in.card : ℝ) ≤
          (R - 1) ^ (2 * d) * ((G_out.card : ℝ) - (G_in.card : ℝ)) := by
        nlinarith
      have hRm1_pow : 0 < (R - 1) ^ (2 * d) := by positivity
      have hα_mul : α * (G_in.card : ℝ) ≤ (G_out.card : ℝ) - (G_in.card : ℝ) := by
        dsimp [α]
        rw [div_mul_eq_mul_div, div_le_iff₀ hRm1_pow]
        linarith
      linarith
    have hrk_pos : ∀ k : ℕ, 0 < ((2 * k + 1 : ℕ) : ℝ) * R := fun _ => by positivity
    have hpow_growth : ∀ k : ℕ,
        (1 + α) ^ k ≤ ((omaLatBall hd Λ hρ hΛ 0 (hrk_pos k)).card : ℝ) := by
      intro k
      induction k with
      | zero =>
        simp only [pow_zero, Nat.mul_zero, zero_add, Nat.cast_one, one_mul]
        exact_mod_cast h0_card_ge1
      | succ k ih =>
        have hst := hstep (hrk_pos k)
        have hrad_eq : ((2 * k + 1 : ℕ) : ℝ) * R + 2 * R = ((2 * (k + 1) + 1 : ℕ) : ℝ) * R := by
          push_cast; ring
        have hcard_eq : (omaLatBall hd Λ hρ hΛ 0 (by linarith [hrk_pos k] :
              0 < ((2 * k + 1 : ℕ) : ℝ) * R + 2 * R)).card =
            (omaLatBall hd Λ hρ hΛ 0 (hrk_pos (k + 1))).card := by
          congr 1
          ext v
          rw [mem_omaLatBall, mem_omaLatBall, hrad_eq]
        rw [hcard_eq] at hst
        rw [pow_succ, mul_comm ((1 + α) ^ k) (1 + α)]
        exact le_trans (mul_le_mul_of_nonneg_left ih (by positivity)) hst
    refine oma_exp_beats_poly hα_pos (A := 4 * R / ρ) (B := 2 * R / ρ + 1)
      (by positivity) (by positivity) (2 * d) (fun k => ?_)
    have h1 := hpow_growth k
    have h2 := oma_lattice_finset_card_bound hd hρ hΛ 0 (hrk_pos k) _
      (fun v hv => (mem_omaLatBall hd hρ hΛ (hrk_pos k)).1 hv)
    have h3 : (2 * (((2 * k + 1 : ℕ) : ℝ) * R) / ρ + 1) ^ (2 * d) =
        (4 * R / ρ * (k : ℝ) + (2 * R / ρ + 1)) ^ (2 * d) := by
      congr 1; push_cast; field_simp; ring
    linarith [h3]
  obtain ⟨w, hw_pos, hw_ratio⟩ := hexists_w
  let A := omaLatBall hd Λ hρ hΛ w hR_pos
  let A_in := omaLatBall hd Λ hρ hΛ w hRm1
  let U : Finset ℝ² := A.image (fun v : Λ => π v)
  have hU_card : U.card = A.card := Finset.card_image_of_injective A hπ
  refine ⟨U, by rw [hU_card]; exact hw_pos, ?_, ?_⟩
  · rw [hU_card]
    exact oma_lattice_finset_card_bound hd hρ hΛ w hR_pos A
      (fun v hv => (mem_omaLatBall hd hρ hΛ hR_pos).1 hv)
  · have hpairs : A_in.card * S.card ≤
        (U.offDiag.filter (fun p : ℝ² × ℝ² => dist p.1 p.2 = 1)).card := by
      let pairMap : Λ × Λ → ℝ² × ℝ² := fun vs => (π (vs.1 + vs.2), π vs.1)
      have hmaps : ∀ vs ∈ A_in ×ˢ S,
          pairMap vs ∈ U.offDiag.filter (fun p : ℝ² × ℝ² => dist p.1 p.2 = 1) := by
        intro vs hvs
        rcases Finset.mem_product.1 hvs with ⟨hv1_in, hsS⟩
        have hv1_ball : dist (vs.1 : E) w < R - 1 :=
          Metric.mem_ball.1 ((mem_omaLatBall hd hρ hΛ hRm1).1 hv1_in)
        have hs_norm : ‖(vs.2 : E)‖ ≤ 1 := hS_norm vs.2 hsS
        have hv1_A : vs.1 ∈ A := by
          rw [mem_omaLatBall hd hρ hΛ hR_pos, Metric.mem_ball]
          linarith
        have hv2_A : vs.1 + vs.2 ∈ A := by
          rw [mem_omaLatBall hd hρ hΛ hR_pos, Metric.mem_ball, dist_eq_norm]
          have hadd : (((vs.1 + vs.2 : Λ) : E) - w) = ((vs.1 : E) - w) + (vs.2 : E) := by
            push_cast; abel
          rw [hadd]
          have htri := norm_add_le ((vs.1 : E) - w) (vs.2 : E)
          rw [dist_eq_norm] at hv1_ball
          linarith
        have hdist1 : dist (π (vs.1 + vs.2)) (π vs.1) = 1 := by
          rw [dist_eq_norm, map_add, add_sub_cancel_left]
          exact hS_proj vs.2 hsS
        have hne_u : π (vs.1 + vs.2) ≠ π vs.1 := by
          intro heq
          rw [heq, dist_self] at hdist1
          norm_num at hdist1
        refine Finset.mem_filter.2 ⟨Finset.mem_offDiag.2 ⟨?_, ?_, hne_u⟩, hdist1⟩
        · exact Finset.mem_image.2 ⟨vs.1 + vs.2, hv2_A, rfl⟩
        · exact Finset.mem_image.2 ⟨vs.1, hv1_A, rfl⟩
      have hinj_pair : Set.InjOn pairMap ((A_in ×ˢ S : Finset (Λ × Λ)) : Set (Λ × Λ)) := by
        intro vs1 _ vs2 _ heq
        have heq2 : π vs1.1 = π vs2.1 := congrArg Prod.snd heq
        have hv1 : vs1.1 = vs2.1 := hπ heq2
        have heq1 : π (vs1.1 + vs1.2) = π (vs2.1 + vs2.2) := congrArg Prod.fst heq
        have hv12 : vs1.1 + vs1.2 = vs2.1 + vs2.2 := hπ heq1
        have hv2 : vs1.2 = vs2.2 := add_left_cancel (hv1 ▸ hv12)
        exact Prod.ext hv1 hv2
      have hcard_prod : (A_in ×ˢ S).card = A_in.card * S.card := Finset.card_product A_in S
      rw [← hcard_prod, ← Finset.card_image_of_injOn hinj_pair]
      refine Finset.card_le_card (fun p hp => ?_)
      obtain ⟨vs, hvs, rfl⟩ := Finset.mem_image.1 hp
      exact hmaps vs hvs
    have hord_le := oma_ordered_unit_le_two_unitDistNum U
    have hnat_le : A_in.card * S.card ≤ 2 * unitDistNum U := le_trans hpairs hord_le
    have hreal_le : (A_in.card : ℝ) * (S.card : ℝ) ≤ 2 * (unitDistNum U : ℝ) := by
      exact_mod_cast hnat_le
    rw [hU_card]
    calc c * (S.card : ℝ) * (A.card : ℝ)
      _ = (c * (A.card : ℝ)) * (S.card : ℝ) := by ring
      _ ≤ (A_in.card : ℝ) * (S.card : ℝ) :=
          mul_le_mul_of_nonneg_right hw_ratio (Nat.cast_nonneg _)
      _ ≤ 2 * (unitDistNum U : ℝ) := hreal_le

end Lattice
section Ideals

/-!
# Proof of Sawin `H4` (`Erdos90.erdos_90.variants.sawin_explicit.R1.H4`)

Ideal family construction, CM norm-1 identity on complex embeddings, and Euclidean lattice embedding.
-/

open NumberField EuclideanGeometry
open scoped EuclideanGeometry

namespace H4Proof

private lemma cm_norm_one_embedding_norm
    (F K : Type) [Field F] [CharZero F] [NumberField F] [IsTotallyReal F]
    [Field K] [CharZero K] [NumberField K] [IsTotallyComplex K]
    [Algebra F K] [Algebra.IsQuadraticExtension F K]
    {β : K} (hβ : Algebra.norm F β = 1) (φ : K →+* ℂ) : ‖φ β‖ = 1 := by
  classical
  have : IsCMField K := IsCMField.ofCMExtension F K
  let τ : K ≃ₐ[F] K :=
    { toRingEquiv := (IsCMField.complexConj K).toRingEquiv
      commutes' := fun r => by
        change IsCMField.complexConj K
            (algebraMap (maximalRealSubfield K) K (CMExtension.equivMaximalRealSubfield F K r)) =
          algebraMap (maximalRealSubfield K) K (CMExtension.equivMaximalRealSubfield F K r)
        exact (IsCMField.complexConj K).commutes _ }
  have hτ_ne : τ ≠ 1 := by
    intro h
    apply IsCMField.complexConj_ne_one K
    ext x
    exact congr_arg (fun σ : K ≃ₐ[F] K => σ x) h
  have : IsGalois F K := Algebra.IsQuadraticExtension.isGalois F K
  have hcard : Nat.card (K ≃ₐ[F] K) = 2 := by
    rw [IsGalois.card_aut_eq_finrank F K, Algebra.IsQuadraticExtension.finrank_eq_two F K]
  have huniv : (Finset.univ : Finset (K ≃ₐ[F] K)) = {1, τ} := by
    refine (Finset.eq_univ_of_card {1, τ} ?_).symm
    rw [Finset.card_pair hτ_ne.symm, ← Nat.card_eq_fintype_card, hcard]
  have hprod : algebraMap F K (Algebra.norm F β) = β * IsCMField.complexConj K β := by
    rw [Algebra.norm_eq_prod_automorphisms F β, huniv, Finset.prod_pair hτ_ne.symm]
    rfl
  rw [hβ, map_one] at hprod
  have hφ : φ β * starRingEnd ℂ (φ β) = 1 := by
    have h0 := congr_arg φ hprod.symm
    rwa [map_mul, map_one, IsCMField.complexEmbedding_complexConj] at h0
  have hnorm : ‖φ β‖ * ‖φ β‖ = 1 := by
    have h0 := congr_arg (fun z : ℂ => ‖z‖) hφ
    simpa [norm_mul, Complex.norm_conj] using h0
  by_contra! hne
  rcases lt_or_gt_of_ne hne with h | h <;> nlinarith [norm_nonneg (φ β)]

private lemma inv_ideal_norm_lower
    (K : Type) [Field K] [NumberField K]
    (J₀ : Ideal (𝓞 K)) (hJ₀ : J₀ ≠ ⊥) (habs_pos : 0 < Ideal.absNorm J₀)
    {x : K} (hx0 : x ≠ 0)
    (hxJ : ∀ a ∈ J₀, ∃ b : 𝓞 K, algebraMap (𝓞 K) K b = x * algebraMap (𝓞 K) K a) :
    (Ideal.absNorm J₀ : ℝ)⁻¹ ≤ |(Algebra.norm ℚ x : ℝ)| := by
  rcases IsFractionRing.div_surjective (𝓞 K) x with ⟨n, m, hm_nzd, rfl⟩
  have hm0 : m ≠ 0 := nonZeroDivisors.ne_zero hm_nzd
  have hmK : algebraMap (𝓞 K) K m ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr hm0
  have hn0 : n ≠ 0 := by
    intro h
    apply hx0
    simp [h]
  have hle : Ideal.span {n} * J₀ ≤ Ideal.span {m} := by
    rw [Ideal.mul_le]
    intro r hr a ha
    rw [Ideal.mem_span_singleton] at hr
    rcases hr with ⟨c, rfl⟩
    rcases hxJ a ha with ⟨b, hb⟩
    have hmul : algebraMap (𝓞 K) K (n * a) = algebraMap (𝓞 K) K (m * b) := by
      calc algebraMap (𝓞 K) K (n * a)
          = (algebraMap (𝓞 K) K n / algebraMap (𝓞 K) K m * algebraMap (𝓞 K) K m) *
              algebraMap (𝓞 K) K a := by rw [map_mul, div_mul_cancel₀ _ hmK]
        _ = algebraMap (𝓞 K) K m *
              (algebraMap (𝓞 K) K n / algebraMap (𝓞 K) K m * algebraMap (𝓞 K) K a) := by
            ring
        _ = algebraMap (𝓞 K) K (m * b) := by rw [← hb, map_mul]
    have hna : n * a = m * b := (IsFractionRing.injective (𝓞 K) K) hmul
    rw [Ideal.mem_span_singleton]
    refine ⟨c * b, ?_⟩
    calc (n * c) * a = c * (n * a) := by ring
      _ = c * (m * b) := by rw [hna]
      _ = m * (c * b) := by ring
  have hdvd : Ideal.absNorm (Ideal.span {m}) ∣
      Ideal.absNorm (Ideal.span {n}) * Ideal.absNorm J₀ := by
    rw [← map_mul]
    exact Ideal.absNorm_dvd_absNorm_of_le hle
  have hnorm_n0 : Algebra.norm ℤ n ≠ 0 := by
    intro h0
    have hq0 : Algebra.norm ℚ (algebraMap (𝓞 K) K n) = 0 := by
      rw [← Algebra.coe_norm_int, h0, Int.cast_zero]
    rw [Algebra.norm_eq_zero_iff] at hq0
    exact hn0 ((IsFractionRing.injective (𝓞 K) K) (by simpa using hq0))
  have hrhs_pos : 0 < Ideal.absNorm (Ideal.span {n}) * Ideal.absNorm J₀ := by
    rw [Ideal.absNorm_span_singleton]
    exact Nat.mul_pos (Int.natAbs_pos.mpr hnorm_n0) habs_pos
  have hnat_le : Ideal.absNorm (Ideal.span {m}) ≤
      Ideal.absNorm (Ideal.span {n}) * Ideal.absNorm J₀ :=
    Nat.le_of_dvd hrhs_pos hdvd
  rw [Ideal.absNorm_span_singleton, Ideal.absNorm_span_singleton] at hnat_le
  have hreal_le : |(Algebra.norm ℤ m : ℝ)| ≤ |(Algebra.norm ℤ n : ℝ)| * (Ideal.absNorm J₀ : ℝ) := by
    have hcast : ((Algebra.norm ℤ m).natAbs : ℝ) ≤
        ((Algebra.norm ℤ n).natAbs : ℝ) * (Ideal.absNorm J₀ : ℝ) := by
      exact_mod_cast hnat_le
    simpa [Nat.cast_natAbs] using hcast
  have hm_norm_ne : Algebra.norm ℚ (algebraMap (𝓞 K) K m) ≠ 0 := by
    rw [Ne, Algebra.norm_eq_zero_iff]
    exact hmK
  have hq_rel : Algebra.norm ℚ (algebraMap (𝓞 K) K n / algebraMap (𝓞 K) K m) =
      Algebra.norm ℚ (algebraMap (𝓞 K) K n) / Algebra.norm ℚ (algebraMap (𝓞 K) K m) := by
    rw [eq_div_iff hm_norm_ne, ← map_mul, div_mul_cancel₀ _ hmK]
  have hr_eq : (Algebra.norm ℤ m : ℝ) = (Algebra.norm ℚ (algebraMap (𝓞 K) K m) : ℝ) := by
    have h := congr_arg ((↑) : ℚ → ℝ) (Algebra.coe_norm_int m)
    simpa using h
  have hr_eq_n : (Algebra.norm ℤ n : ℝ) = (Algebra.norm ℚ (algebraMap (𝓞 K) K n) : ℝ) := by
    have h := congr_arg ((↑) : ℚ → ℝ) (Algebra.coe_norm_int n)
    simpa using h
  have hxm_abs : |(Algebra.norm ℚ (algebraMap (𝓞 K) K n / algebraMap (𝓞 K) K m) : ℝ)| =
      |(Algebra.norm ℚ (algebraMap (𝓞 K) K n) : ℝ)| /
        |(Algebra.norm ℚ (algebraMap (𝓞 K) K m) : ℝ)| := by
    rw [hq_rel, Rat.cast_div, abs_div]
  have hm_abs_pos : 0 < |(Algebra.norm ℚ (algebraMap (𝓞 K) K m) : ℝ)| := by
    rw [abs_pos]
    exact_mod_cast hm_norm_ne
  have hJ_pos : (0 : ℝ) < (Ideal.absNorm J₀ : ℝ) := by exact_mod_cast habs_pos
  rw [hr_eq, hr_eq_n] at hreal_le
  rw [hxm_abs, le_div_iff₀ hm_abs_pos]
  calc (Ideal.absNorm J₀ : ℝ)⁻¹ * |(Algebra.norm ℚ (algebraMap (𝓞 K) K m) : ℝ)|
      ≤ (Ideal.absNorm J₀ : ℝ)⁻¹ * (|(Algebra.norm ℚ (algebraMap (𝓞 K) K n) : ℝ)| *
          (Ideal.absNorm J₀ : ℝ)) := by gcongr
    _ = |(Algebra.norm ℚ (algebraMap (𝓞 K) K n) : ℝ)| := by
          rw [mul_left_comm, inv_mul_cancel₀ hJ_pos.ne', mul_one]

private noncomputable def idxEquiv (d : ℕ) : Fin d × Fin 2 ≃ Fin (2 * d) where
  toFun p := ⟨2 * p.1.1 + p.2.1, by omega⟩
  invFun q := (⟨q.1 / 2, by omega⟩, ⟨q.1 % 2, by omega⟩)
  left_inv p := by
    rcases p with ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
    ext <;> dsimp <;> omega
  right_inv q := by
    rcases q with ⟨q, hq⟩
    ext
    dsimp
    omega

private lemma h4_aux
    (F K : Type) [Field F] [CharZero F] [NumberField F] [IsTotallyReal F]
    [Field K] [CharZero K] [NumberField K] [IsTotallyComplex K]
    [Algebra F K] [Algebra.IsQuadraticExtension F K]
    (hd_pos : 1 ≤ Module.finrank ℚ F)
    (S_Q : Finset ℕ) (e f k : ℕ → ℕ) (C_loss : ℝ)
    (_hC_pos : 0 < C_loss)
    (hSQ : ∀ p ∈ S_Q, p.Prime ∧ 1 ≤ e p ∧ 1 ≤ f p ∧ 1 ≤ k p)
    (hP_hyp : ∀ p ∈ S_Q, ∀ 𝔭 ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 F),
      𝔭.ramificationIdx ℤ = e p ∧ 𝔭.inertiaDeg ℤ ≤ f p ∧ Nat.card (𝔭.primesOver (𝓞 K)) = 2)
    (hH3 : ∀ (L : Finset (Ideal (𝓞 K))),
      L.Nonempty → (∀ J ∈ L, J ≠ ⊥) →
      (∀ J₁ ∈ L, ∀ J₂ ∈ L, Ideal.relNorm (𝓞 F) J₁ = Ideal.relNorm (𝓞 F) J₂) →
      ∃ J₀ ∈ L, ∃ B : Finset K,
        (∀ β ∈ B, (∀ a ∈ J₀, ∃ b : 𝓞 K, algebraMap (𝓞 K) K b = β * algebraMap (𝓞 K) K a) ∧
          Algebra.norm F β = 1) ∧
        (L.card : ℝ) ≤ (B.card : ℝ) * C_loss) :
    ∃ (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin (2 * Module.finrank ℚ F))))
      (ρ : ℝ) (π : Λ →+ ℝ²) (S : Finset Λ),
      0 < ρ ∧
      (∀ v : Λ, v ≠ 0 → ρ ≤ ‖(v : EuclideanSpace ℝ (Fin (2 * Module.finrank ℚ F)))‖) ∧
      Function.Injective π ∧
      (∀ v ∈ S, ‖(v : EuclideanSpace ℝ (Fin (2 * Module.finrank ℚ F)))‖ ≤ 1) ∧
      (∀ v ∈ S, ‖π v‖ = 1) ∧
      ρ⁻¹ ≤ ∏ p ∈ S_Q, (p : ℝ) ^ ((k p : ℝ) / (2 * (e p : ℝ))) ∧
      ∏ p ∈ S_Q, ((k p : ℝ) + 1) ^ ((Module.finrank ℚ F : ℝ) / ((e p : ℝ) * (f p : ℝ))) ≤
        (S.card : ℝ) * C_loss := by
  classical
  let d : ℕ := Module.finrank ℚ F
  have hfin_OF_OK : Module.finrank (𝓞 F) (𝓞 K) = 2 := by
    rw [← IsFractionRing.finrank_eq (𝓞 F) F (𝓞 K) K,
      Algebra.IsQuadraticExtension.finrank_eq_two F K]
  have hfin_Z_OF : Module.finrank ℤ (𝓞 F) = d := by
    exact NumberField.RingOfIntegers.rank F
  have hIp_max : ∀ p : {p // p ∈ S_Q}, (Ideal.span {(p.1 : ℤ)} : Ideal ℤ).IsMaximal := fun p =>
    have hp : p.1.Prime := (hSQ p.1 p.2).1
    have hne : (Ideal.span {(p.1 : ℤ)} : Ideal ℤ) ≠ ⊥ := by
      rw [Ne, Ideal.span_singleton_eq_bot]
      exact Int.natCast_ne_zero.mpr hp.ne_zero
    ((Ideal.span_singleton_prime (Int.natCast_ne_zero.mpr hp.ne_zero)).mpr
      (Nat.prime_iff_prime_int.mp hp)).isMaximal hne
  let Idx := Σ p : {p // p ∈ S_Q}, ((Ideal.span {(p.1 : ℤ)}).primesOver (𝓞 F))
  have h_pair : ∀ x : Idx,
      ∃ (q₁ q₂ : (x.2.1).primesOver (𝓞 K)),
        q₁ ≠ q₂ ∧ (q₁.1.inertiaDeg (𝓞 F) = 1 ∧ q₂.1.inertiaDeg (𝓞 F) = 1) := by
    intro x
    have hp_prime : x.1.1.Prime := (hSQ x.1.1 x.1.2).1
    have hIp_ne : (Ideal.span {(x.1.1 : ℤ)} : Ideal ℤ) ≠ ⊥ := by
      rw [Ne, Ideal.span_singleton_eq_bot]
      exact Int.natCast_ne_zero.mpr hp_prime.ne_zero
    have h𝔭_prime : x.2.1.IsPrime := x.2.2.1
    have h𝔭_ne : x.2.1 ≠ ⊥ := Ideal.ne_bot_of_mem_primesOver hIp_ne x.2.2
    have h𝔭_max : x.2.1.IsMaximal := h𝔭_prime.isMaximal h𝔭_ne
    have hcard2 : Nat.card ((x.2.1).primesOver (𝓞 K)) = 2 :=
      (hP_hyp x.1.1 x.1.2 x.2.1 x.2.2).2.2
    rcases Nat.card_eq_two_iff.mp hcard2 with ⟨q₁, q₂, hq_ne, hq_univ⟩
    have hsum := Ideal.sum_ramification_inertia_eq_finrank x.2.1 (𝓞 K)
    rw [hfin_OF_OK] at hsum
    have huniv : (Finset.univ : Finset ((x.2.1).primesOver (𝓞 K))) = {q₁, q₂} := by
      ext q
      have hmem : q ∈ ({q₁, q₂} : Set ((x.2.1).primesOver (𝓞 K))) := by
        rw [hq_univ]; trivial
      simpa using hmem
    rw [huniv, Finset.sum_pair hq_ne] at hsum
    have : q₁.1.IsPrime := q₁.2.1
    have : q₂.1.IsPrime := q₂.2.1
    have hpos_e1 : 0 < q₁.1.ramificationIdx (𝓞 F) := Ideal.ramificationIdx_pos q₁.1 (𝓞 F)
    have hpos_f1 : 0 < q₁.1.inertiaDeg (𝓞 F) := Ideal.inertiaDeg_pos q₁.1 (𝓞 F)
    have hpos_e2 : 0 < q₂.1.ramificationIdx (𝓞 F) := Ideal.ramificationIdx_pos q₂.1 (𝓞 F)
    have hpos_f2 : 0 < q₂.1.inertiaDeg (𝓞 F) := Ideal.inertiaDeg_pos q₂.1 (𝓞 F)
    have hmul1 : 1 ≤ q₁.1.ramificationIdx (𝓞 F) * q₁.1.inertiaDeg (𝓞 F) :=
      Nat.succ_le_of_lt (Nat.mul_pos hpos_e1 hpos_f1)
    have hmul2 : 1 ≤ q₂.1.ramificationIdx (𝓞 F) * q₂.1.inertiaDeg (𝓞 F) :=
      Nat.succ_le_of_lt (Nat.mul_pos hpos_e2 hpos_f2)
    have heq1 : q₁.1.ramificationIdx (𝓞 F) * q₁.1.inertiaDeg (𝓞 F) = 1 := by omega
    have heq2 : q₂.1.ramificationIdx (𝓞 F) * q₂.1.inertiaDeg (𝓞 F) = 1 := by omega
    have hf1 : q₁.1.inertiaDeg (𝓞 F) = 1 := by
      by_contra h
      have : 2 ≤ q₁.1.inertiaDeg (𝓞 F) := by omega
      nlinarith
    have hf2 : q₂.1.inertiaDeg (𝓞 F) = 1 := by
      by_contra h
      have : 2 ≤ q₂.1.inertiaDeg (𝓞 F) := by omega
      nlinarith
    exact ⟨q₁, q₂, hq_ne, hf1, hf2⟩
  choose q₁ q₂ hq_ne hq_inert using h_pair
  have hrelNorm_q1 : ∀ x : Idx, Ideal.relNorm (𝓞 F) (q₁ x).1 = x.2.1 := by
    intro x
    have hp_prime : x.1.1.Prime := (hSQ x.1.1 x.1.2).1
    have hIp_ne : (Ideal.span {(x.1.1 : ℤ)} : Ideal ℤ) ≠ ⊥ := by
      rw [Ne, Ideal.span_singleton_eq_bot]
      exact Int.natCast_ne_zero.mpr hp_prime.ne_zero
    have h𝔭_ne : x.2.1 ≠ ⊥ := Ideal.ne_bot_of_mem_primesOver hIp_ne x.2.2
    have h𝔭_max : x.2.1.IsMaximal := x.2.2.1.isMaximal h𝔭_ne
    have hq1_ne : (q₁ x).1 ≠ ⊥ := Ideal.ne_bot_of_mem_primesOver h𝔭_ne (q₁ x).2
    have hq1_max : (q₁ x).1.IsMaximal := (q₁ x).2.1.isMaximal hq1_ne
    have hlo : (q₁ x).1.LiesOver x.2.1 := (q₁ x).2.2
    rw [Ideal.relNorm_eq_pow_of_isMaximal (R := 𝓞 F) (q₁ x).1 x.2.1,
      (hq_inert x).1, pow_one]
  have hrelNorm_q2 : ∀ x : Idx, Ideal.relNorm (𝓞 F) (q₂ x).1 = x.2.1 := by
    intro x
    have hp_prime : x.1.1.Prime := (hSQ x.1.1 x.1.2).1
    have hIp_ne : (Ideal.span {(x.1.1 : ℤ)} : Ideal ℤ) ≠ ⊥ := by
      rw [Ne, Ideal.span_singleton_eq_bot]
      exact Int.natCast_ne_zero.mpr hp_prime.ne_zero
    have h𝔭_ne : x.2.1 ≠ ⊥ := Ideal.ne_bot_of_mem_primesOver hIp_ne x.2.2
    have h𝔭_max : x.2.1.IsMaximal := x.2.2.1.isMaximal h𝔭_ne
    have hq2_ne : (q₂ x).1 ≠ ⊥ := Ideal.ne_bot_of_mem_primesOver h𝔭_ne (q₂ x).2
    have hq2_max : (q₂ x).1.IsMaximal := (q₂ x).2.1.isMaximal hq2_ne
    have hlo : (q₂ x).1.LiesOver x.2.1 := (q₂ x).2.2
    rw [Ideal.relNorm_eq_pow_of_isMaximal (R := 𝓞 F) (q₂ x).1 x.2.1,
      (hq_inert x).2, pow_one]
  let G := ∀ x : Idx, Fin (k x.1.1 + 1)
  let Jfun : G → Ideal (𝓞 K) := fun g =>
    ∏ x : Idx, (q₁ x).1 ^ (g x : ℕ) * (q₂ x).1 ^ (k x.1.1 - (g x : ℕ))
  let L : Finset (Ideal (𝓞 K)) := Finset.univ.image Jfun
  have hL_ne : L.Nonempty := Finset.Nonempty.image Finset.univ_nonempty Jfun
  have hq1_ne_bot : ∀ x : Idx, (q₁ x).1 ≠ ⊥ := fun x => by
    have hp_prime : x.1.1.Prime := (hSQ x.1.1 x.1.2).1
    have hIp_ne : (Ideal.span {(x.1.1 : ℤ)} : Ideal ℤ) ≠ ⊥ := by
      rw [Ne, Ideal.span_singleton_eq_bot]
      exact Int.natCast_ne_zero.mpr hp_prime.ne_zero
    exact Ideal.ne_bot_of_mem_primesOver
      (Ideal.ne_bot_of_mem_primesOver hIp_ne x.2.2) (q₁ x).2
  have hq2_ne_bot : ∀ x : Idx, (q₂ x).1 ≠ ⊥ := fun x => by
    have hp_prime : x.1.1.Prime := (hSQ x.1.1 x.1.2).1
    have hIp_ne : (Ideal.span {(x.1.1 : ℤ)} : Ideal ℤ) ≠ ⊥ := by
      rw [Ne, Ideal.span_singleton_eq_bot]
      exact Int.natCast_ne_zero.mpr hp_prime.ne_zero
    exact Ideal.ne_bot_of_mem_primesOver
      (Ideal.ne_bot_of_mem_primesOver hIp_ne x.2.2) (q₂ x).2
  have hJ_ne_bot : ∀ g : G, Jfun g ≠ ⊥ := fun g => by
    change (∏ x : Idx, (q₁ x).1 ^ (g x : ℕ) * (q₂ x).1 ^ (k x.1.1 - (g x : ℕ))) ≠ 0
    rw [Finset.prod_ne_zero_iff]
    intro x _
    exact mul_ne_zero (pow_ne_zero _ (hq1_ne_bot x)) (pow_ne_zero _ (hq2_ne_bot x))
  have hL_ne_bot : ∀ J ∈ L, J ≠ ⊥ := by
    intro J hJ
    rcases Finset.mem_image.mp hJ with ⟨g, _, rfl⟩
    exact hJ_ne_bot g
  have hrelNorm_J : ∀ g : G, Ideal.relNorm (𝓞 F) (Jfun g) = ∏ x : Idx, x.2.1 ^ (k x.1.1) := by
    intro g
    simp only [Jfun, map_prod, map_mul, map_pow, hrelNorm_q1, hrelNorm_q2]
    refine Finset.prod_congr rfl fun x _ => ?_
    rw [← pow_add]
    congr 1
    have hle : (g x : ℕ) ≤ k x.1.1 := Nat.le_of_lt_succ (g x).isLt
    omega
  have hL_rel : ∀ J₁ ∈ L, ∀ J₂ ∈ L, Ideal.relNorm (𝓞 F) J₁ = Ideal.relNorm (𝓞 F) J₂ := by
    intro J₁ hJ₁ J₂ hJ₂
    rcases Finset.mem_image.mp hJ₁ with ⟨g₁, _, rfl⟩
    rcases Finset.mem_image.mp hJ₂ with ⟨g₂, _, rfl⟩
    rw [hrelNorm_J g₁, hrelNorm_J g₂]
  have hidx_eq : ∀ {x y : Idx}, x.2.1 = y.2.1 → x = y := by
    intro x y hxy
    rcases x with ⟨⟨p, hp⟩, ⟨𝔭, h𝔭⟩⟩
    rcases y with ⟨⟨q, hq⟩, ⟨𝔮, h𝔮⟩⟩
    dsimp at hxy
    have hcomap : Ideal.span {(p : ℤ)} = Ideal.span {(q : ℤ)} := by
      have h1 : Ideal.comap (algebraMap ℤ (𝓞 F)) 𝔭 = Ideal.span {(p : ℤ)} :=
        (Ideal.liesOver_iff _ _).mp h𝔭.2 |>.symm
      have h2 : Ideal.comap (algebraMap ℤ (𝓞 F)) 𝔮 = Ideal.span {(q : ℤ)} :=
        (Ideal.liesOver_iff _ _).mp h𝔮.2 |>.symm
      rw [← h1, ← h2, hxy]
    have hpq : p = q := by
      have hnorm := congr_arg Ideal.absNorm hcomap
      simpa [Ideal.absNorm_span_natCast] using hnorm
    subst hpq
    have h𝔭𝔮 : (⟨𝔭, h𝔭⟩ : (Ideal.span {(p : ℤ)}).primesOver (𝓞 F)) = ⟨𝔮, h𝔮⟩ :=
      Subtype.ext hxy
    rw [h𝔭𝔮]
  have hq1_q1 : ∀ {x y : Idx}, (q₁ x).1 = (q₁ y).1 → x = y := by
    intro x y h
    apply hidx_eq
    have h1 : x.2.1 = Ideal.comap (algebraMap (𝓞 F) (𝓞 K)) (q₁ x).1 :=
      (Ideal.liesOver_iff _ _).mp (q₁ x).2.2
    have h2 : y.2.1 = Ideal.comap (algebraMap (𝓞 F) (𝓞 K)) (q₁ y).1 :=
      (Ideal.liesOver_iff _ _).mp (q₁ y).2.2
    rw [h1, h2, h]
  have hq1_q2 : ∀ x y : Idx, (q₁ x).1 ≠ (q₂ y).1 := by
    intro x y h
    have hxy : x = y := by
      apply hidx_eq
      have h1 : x.2.1 = Ideal.comap (algebraMap (𝓞 F) (𝓞 K)) (q₁ x).1 :=
        (Ideal.liesOver_iff _ _).mp (q₁ x).2.2
      have h2 : y.2.1 = Ideal.comap (algebraMap (𝓞 F) (𝓞 K)) (q₂ y).1 :=
        (Ideal.liesOver_iff _ _).mp (q₂ y).2.2
      rw [h1, h2, h]
    subst hxy
    exact hq_ne x (Subtype.ext h)
  have hJ_inj : Function.Injective Jfun := by
    intro g₁ g₂ heq
    ext x
    have hcount : ∀ g : G,
        (UniqueFactorizationMonoid.normalizedFactors (Jfun g)).count (q₁ x).1 = (g x : ℕ) := by
      intro g
      have hnorm_prod : ∀ s : Finset Idx, ∀ u : Idx → Ideal (𝓞 K),
          (∀ y ∈ s, u y ≠ ⊥) →
          UniqueFactorizationMonoid.normalizedFactors (∏ y ∈ s, u y) =
            ∑ y ∈ s, UniqueFactorizationMonoid.normalizedFactors (u y) := by
        intro s u hu
        induction s using Finset.induction_on with
        | empty =>
          rw [Finset.prod_empty, Finset.sum_empty]
          exact UniqueFactorizationMonoid.normalizedFactors_one
        | @insert a s has ih =>
          rw [Finset.prod_insert has, Finset.sum_insert has]
          have ha : u a ≠ 0 := hu a (Finset.mem_insert_self a s)
          have hs : ∏ y ∈ s, u y ≠ 0 := by
            rw [Finset.prod_ne_zero_iff]
            intro y hy
            exact hu y (Finset.mem_insert_of_mem hy)
          rw [UniqueFactorizationMonoid.normalizedFactors_mul ha hs, ih]
          intro y hy
          exact hu y (Finset.mem_insert_of_mem hy)
      have hfac := hnorm_prod Finset.univ
        (fun y => (q₁ y).1 ^ (g y : ℕ) * (q₂ y).1 ^ (k y.1.1 - (g y : ℕ)))
        (fun y _ => mul_ne_zero (pow_ne_zero _ (hq1_ne_bot y)) (pow_ne_zero _ (hq2_ne_bot y)))
      have hcount_sum : ∀ (s : Finset Idx) (m : Idx → Multiset (Ideal (𝓞 K))),
          Multiset.count (q₁ x).1 (∑ y ∈ s, m y) = ∑ y ∈ s, Multiset.count (q₁ x).1 (m y) := by
        intro s m
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a s has ih =>
          rw [Finset.sum_insert has, Finset.sum_insert has, Multiset.count_add, ih]
      change (UniqueFactorizationMonoid.normalizedFactors
        (∏ y : Idx, (q₁ y).1 ^ (g y : ℕ) * (q₂ y).1 ^ (k y.1.1 - (g y : ℕ)))).count (q₁ x).1 = _
      rw [hfac, hcount_sum]
      have hterm : ∀ y : Idx,
          (UniqueFactorizationMonoid.normalizedFactors
            ((q₁ y).1 ^ (g y : ℕ) * (q₂ y).1 ^ (k y.1.1 - (g y : ℕ)))).count (q₁ x).1 =
            if y = x then (g x : ℕ) else 0 := by
        intro y
        rw [UniqueFactorizationMonoid.normalizedFactors_mul
            (pow_ne_zero _ (hq1_ne_bot y)) (pow_ne_zero _ (hq2_ne_bot y)),
          Multiset.count_add,
          UniqueFactorizationMonoid.normalizedFactors_pow,
          UniqueFactorizationMonoid.normalizedFactors_pow]
        have hp1 : Prime (q₁ y).1 := Ideal.prime_of_isPrime (hq1_ne_bot y) (q₁ y).2.1
        have hp2 : Prime (q₂ y).1 := Ideal.prime_of_isPrime (hq2_ne_bot y) (q₂ y).2.1
        rw [UniqueFactorizationMonoid.normalizedFactors_irreducible hp1.irreducible,
          UniqueFactorizationMonoid.normalizedFactors_irreducible hp2.irreducible,
          normalize_eq, normalize_eq]
        simp only [Multiset.count_nsmul, Multiset.count_singleton]
        have hne2 : (q₁ x).1 ≠ (q₂ y).1 := hq1_q2 x y
        rw [if_neg hne2, mul_zero, add_zero]
        by_cases hyx : y = x
        · subst hyx
          simp
        · have hne1 : (q₁ x).1 ≠ (q₁ y).1 := fun h => hyx (hq1_q1 h).symm
          rw [if_neg hne1, if_neg hyx]
          simp
      simp_rw [hterm]
      rw [Finset.sum_eq_single x (fun y _ hy => if_neg hy)
        (fun hx => absurd (Finset.mem_univ x) hx), if_pos rfl]
    have hc1 := hcount g₁
    have hc2 := hcount g₂
    rw [heq] at hc1
    omega
  obtain ⟨J₀, hJ₀_mem, B, hB_prop, hL_card⟩ := hH3 L hL_ne hL_ne_bot hL_rel
  have hJ₀_bot : J₀ ≠ ⊥ := hL_ne_bot J₀ hJ₀_mem
  have hrelNorm_J₀ : Ideal.relNorm (𝓞 F) J₀ = ∏ x : Idx, x.2.1 ^ (k x.1.1) := by
    rcases Finset.mem_image.mp hJ₀_mem with ⟨g₀, _, rfl⟩
    exact hrelNorm_J g₀
  have habsNorm_J₀ : Ideal.absNorm J₀ =
      ∏ p : {p // p ∈ S_Q},
        p.1 ^ (k p.1 * ∑ 𝔭 : (Ideal.span {(p.1 : ℤ)}).primesOver (𝓞 F), 𝔭.1.inertiaDeg ℤ) := by
    rw [← Ideal.absNorm_relNorm (R := 𝓞 F) (I := J₀), hrelNorm_J₀, map_prod]
    simp only [map_pow]
    have hx_norm : ∀ x : Idx, Ideal.absNorm x.2.1 = x.1.1 ^ (x.2.1.inertiaDeg ℤ) := by
      intro x
      have hp_prime : x.1.1.Prime := (hSQ x.1.1 x.1.2).1
      have hIp_ne : (Ideal.span {(x.1.1 : ℤ)} : Ideal ℤ) ≠ ⊥ := by
        rw [Ne, Ideal.span_singleton_eq_bot]
        exact Int.natCast_ne_zero.mpr hp_prime.ne_zero
      have hIp_max : (Ideal.span {(x.1.1 : ℤ)} : Ideal ℤ).IsMaximal :=
        ((Ideal.span_singleton_prime (Int.natCast_ne_zero.mpr hp_prime.ne_zero)).mpr
          (Nat.prime_iff_prime_int.mp hp_prime)).isMaximal hIp_ne
      have h𝔭_ne : x.2.1 ≠ ⊥ := Ideal.ne_bot_of_mem_primesOver hIp_ne x.2.2
      have h𝔭_max : x.2.1.IsMaximal := x.2.2.1.isMaximal h𝔭_ne
      have hlo : x.2.1.LiesOver (Ideal.span {(x.1.1 : ℤ)}) := x.2.2.2
      rw [← Ideal.absNorm_relNorm (R := ℤ) (I := x.2.1),
        Ideal.relNorm_eq_pow_of_isMaximal (R := ℤ) x.2.1 (Ideal.span {(x.1.1 : ℤ)}),
        map_pow, Ideal.absNorm_span_natCast, Module.finrank_self, pow_one]
    simp_rw [hx_norm, ← pow_mul]
    rw [Fintype.prod_sigma]
    refine Finset.prod_congr rfl fun p _ => ?_
    dsimp only
    rw [Finset.prod_pow_eq_pow_sum, ← Finset.sum_mul, mul_comm]
  have hfsum_eq : ∀ p : {p // p ∈ S_Q},
      e p.1 * (∑ 𝔭 : (Ideal.span {(p.1 : ℤ)}).primesOver (𝓞 F), 𝔭.1.inertiaDeg ℤ) = d := by
    intro p
    have hp_prime : p.1.Prime := (hSQ p.1 p.2).1
    have hIp_prime : (Ideal.span {(p.1 : ℤ)} : Ideal ℤ).IsPrime :=
      (Ideal.span_singleton_prime (Int.natCast_ne_zero.mpr hp_prime.ne_zero)).mpr
        (Nat.prime_iff_prime_int.mp hp_prime)
    have hsum := Ideal.sum_ramification_inertia_eq_finrank (Ideal.span {(p.1 : ℤ)}) (𝓞 F)
    rw [hfin_Z_OF] at hsum
    rw [← hsum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun 𝔭 _ => ?_
    rw [(hP_hyp p.1 p.2 𝔭.1 𝔭.2).1]
  have habs_pos : 0 < Ideal.absNorm J₀ := by
    rw [habsNorm_J₀]
    refine Finset.prod_pos fun p _ => pow_pos (hSQ p.1 p.2).1.pos _
  have hL_card_eq : L.card = ∏ p : {p // p ∈ S_Q},
      (k p.1 + 1) ^ Fintype.card ((Ideal.span {(p.1 : ℤ)}).primesOver (𝓞 F)) := by
    rw [Finset.card_image_of_injective Finset.univ hJ_inj, Finset.card_univ,
      Fintype.card_pi, Fintype.prod_sigma]
    simp only [Fintype.card_fin, Finset.prod_const, Finset.card_univ]
  have hprod_lb :
      ∏ p ∈ S_Q, ((k p : ℝ) + 1) ^ ((d : ℝ) / ((e p : ℝ) * (f p : ℝ))) ≤ (L.card : ℝ) := by
    rw [hL_card_eq, Nat.cast_prod, ← Finset.prod_coe_sort S_Q]
    refine Finset.prod_le_prod (fun p _ => by positivity) fun p _ => ?_
    have he_pos : (0 : ℝ) < e p.1 := by exact_mod_cast (hSQ p.1 p.2).2.1
    have hf_pos : (0 : ℝ) < f p.1 := by exact_mod_cast (hSQ p.1 p.2).2.2.1
    have hk_ge : (1 : ℝ) ≤ (k p.1 : ℝ) + 1 := by
      have : (0 : ℝ) ≤ k p.1 := Nat.cast_nonneg _
      linarith
    have hp_prime : p.1.Prime := (hSQ p.1 p.2).1
    have hIp_prime : (Ideal.span {(p.1 : ℤ)} : Ideal ℤ).IsPrime :=
      (Ideal.span_singleton_prime (Int.natCast_ne_zero.mpr hp_prime.ne_zero)).mpr
        (Nat.prime_iff_prime_int.mp hp_prime)
    have hsum := Ideal.sum_ramification_inertia_eq_finrank (Ideal.span {(p.1 : ℤ)}) (𝓞 F)
    rw [hfin_Z_OF] at hsum
    have hd_le_nat :
        d ≤ Fintype.card ((Ideal.span {(p.1 : ℤ)}).primesOver (𝓞 F)) * (e p.1 * f p.1) := by
      calc d = ∑ 𝔭 : (Ideal.span {(p.1 : ℤ)}).primesOver (𝓞 F),
              𝔭.1.ramificationIdx ℤ * 𝔭.1.inertiaDeg ℤ := hsum.symm
        _ ≤ ∑ _ : (Ideal.span {(p.1 : ℤ)}).primesOver (𝓞 F), e p.1 * f p.1 := by
          refine Finset.sum_le_sum fun 𝔭 _ => ?_
          rw [(hP_hyp p.1 p.2 𝔭.1 𝔭.2).1]
          exact Nat.mul_le_mul_left _ (hP_hyp p.1 p.2 𝔭.1 𝔭.2).2.1
        _ = Fintype.card ((Ideal.span {(p.1 : ℤ)}).primesOver (𝓞 F)) * (e p.1 * f p.1) := by
          simp [Finset.sum_const, smul_eq_mul]
    have hd_le_real : (d : ℝ) / ((e p.1 : ℝ) * (f p.1 : ℝ)) ≤
        (Fintype.card ((Ideal.span {(p.1 : ℤ)}).primesOver (𝓞 F)) : ℝ) := by
      rw [div_le_iff₀ (mul_pos he_pos hf_pos)]
      exact_mod_cast hd_le_nat
    calc ((k p.1 : ℝ) + 1) ^ ((d : ℝ) / ((e p.1 : ℝ) * (f p.1 : ℝ)))
        ≤ ((k p.1 : ℝ) + 1) ^
            (Fintype.card ((Ideal.span {(p.1 : ℤ)}).primesOver (𝓞 F)) : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hk_ge hd_le_real
      _ = ((k p.1 + 1) ^ Fintype.card ((Ideal.span {(p.1 : ℤ)}).primesOver (𝓞 F)) : ℕ) := by
          rw [Real.rpow_natCast]
          push_cast
          rfl
  have hd_real_pos : (0 : ℝ) < d := by exact_mod_cast hd_pos
  have hcardW : Fintype.card (InfinitePlace K) = d := by
    have h1 := InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces K
    rw [IsTotallyComplex.nrRealPlaces_eq_zero K, zero_add] at h1
    have h2 : Module.finrank ℚ K = 2 * InfinitePlace.nrComplexPlaces K :=
      IsTotallyComplex.finrank K
    have h3 : Module.finrank ℚ K = d * 2 := by
      rw [← Algebra.IsQuadraticExtension.finrank_eq_two F K]
      exact (Module.finrank_mul_finrank ℚ F K).symm
    omega
  let eW : InfinitePlace K ≃ Fin d := Fintype.equivFinOfCardEq hcardW
  let φ : Fin d → (K →+* ℂ) := fun i => (eW.symm i).embedding
  have hprod_inf : ∀ x : K, ∏ i : Fin d, ‖φ i x‖ ^ 2 = |(Algebra.norm ℚ x : ℝ)| := by
    intro x
    have hterm : ∀ i : Fin d, ‖φ i x‖ ^ 2 = (eW.symm i) x ^ (eW.symm i).mult := by
      intro i
      rw [InfinitePlace.norm_embedding_eq, IsTotallyComplex.mult_eq]
    simp_rw [hterm]
    rw [Equiv.prod_comp eW.symm (fun w : InfinitePlace K => w x ^ w.mult)]
    have hinf := InfinitePlace.prod_eq_abs_norm x
    simpa [Rat.cast_abs] using hinf
  let embedFun : K → (Fin (2 * d) → ℝ) := fun x q =>
    let p := idxEquiv d |>.symm q
    if p.2 = 0 then (φ p.1 x).re / √(d : ℝ) else (φ p.1 x).im / √(d : ℝ)
  let embed : K →+ EuclideanSpace ℝ (Fin (2 * d)) :=
    { toFun := fun x => (EuclideanSpace.equiv (Fin (2 * d)) ℝ).symm (embedFun x)
      map_zero' := by
        apply (EuclideanSpace.equiv (Fin (2 * d)) ℝ).injective
        ext q
        simp [embedFun]
      map_add' := fun x y => by
        apply (EuclideanSpace.equiv (Fin (2 * d)) ℝ).injective
        ext q
        simp only [map_add, ContinuousLinearEquiv.apply_symm_apply, Pi.add_apply, embedFun]
        split_ifs <;> simp [add_div] }
  have hsqrt_ne : √(d : ℝ) ≠ 0 := by positivity
  have hnorm_sq : ∀ x : K, ‖embed x‖ ^ 2 = (d : ℝ)⁻¹ * ∑ i : Fin d, ‖φ i x‖ ^ 2 := by
    intro x
    rw [EuclideanSpace.real_norm_sq_eq]
    have hcomp : ∀ q : Fin (2 * d), (embed x) q = embedFun x q := fun q => rfl
    simp_rw [hcomp]
    rw [← Equiv.sum_comp (idxEquiv d)]
    have hsplit : ∀ i : Fin d,
        (∑ j : Fin 2, (embedFun x (idxEquiv d (i, j))) ^ 2) = ‖φ i x‖ ^ 2 / (d : ℝ) := by
      intro i
      rw [Fin.sum_univ_two]
      have h0 : embedFun x (idxEquiv d (i, 0)) = (φ i x).re / √(d : ℝ) := by
        simp [embedFun, Equiv.symm_apply_apply]
      have h1 : embedFun x (idxEquiv d (i, 1)) = (φ i x).im / √(d : ℝ) := by
        simp [embedFun, Equiv.symm_apply_apply]
      rw [h0, h1, div_pow, div_pow, ← add_div, Real.sq_sqrt hd_real_pos.le]
      have hz : ‖φ i x‖ ^ 2 = (φ i x).re ^ 2 + (φ i x).im ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        ring
      rw [hz]
    simp_rw [Fintype.sum_prod_type, hsplit, ← Finset.sum_div, div_eq_inv_mul]
  let i₀ : Fin d := ⟨0, hd_pos⟩
  have hembed_inj : Function.Injective embed := by
    intro x y hxy
    have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin (2 * d)) => v (idxEquiv d (i₀, 0))) hxy
    have h1 := congr_arg (fun v : EuclideanSpace ℝ (Fin (2 * d)) => v (idxEquiv d (i₀, 1))) hxy
    have h0' : (φ i₀ x).re / √(d : ℝ) = (φ i₀ y).re / √(d : ℝ) := by
      simpa [embed, embedFun, Equiv.symm_apply_apply] using h0
    have h1' : (φ i₀ x).im / √(d : ℝ) = (φ i₀ y).im / √(d : ℝ) := by
      simpa [embed, embedFun, Equiv.symm_apply_apply] using h1
    have hre : (φ i₀ x).re = (φ i₀ y).re := by
      have h := congr_arg (· * √(d : ℝ)) h0'
      simpa [div_mul_cancel₀ _ hsqrt_ne] using h
    have him : (φ i₀ x).im = (φ i₀ y).im := by
      have h := congr_arg (· * √(d : ℝ)) h1'
      simpa [div_mul_cancel₀ _ hsqrt_ne] using h
    exact (φ i₀).injective (Complex.ext hre him)
  let Λ : Submodule ℤ (EuclideanSpace ℝ (Fin (2 * d))) :=
    { carrier := {v | ∃ x : K,
        (∀ a ∈ J₀, ∃ b : 𝓞 K, algebraMap (𝓞 K) K b = x * algebraMap (𝓞 K) K a) ∧
        embed x = v}
      zero_mem' := ⟨0, fun a _ => ⟨0, by simp⟩, by simp⟩
      add_mem' := by
        rintro u v ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
        refine ⟨x + y, fun a ha => ?_, map_add embed x y⟩
        rcases hx a ha with ⟨bx, hbx⟩
        rcases hy a ha with ⟨byy, hby⟩
        refine ⟨bx + byy, ?_⟩
        rw [map_add, hbx, hby, add_mul]
      smul_mem' := by
        rintro c v ⟨x, hx, rfl⟩
        refine ⟨(c : ℤ) • x, fun a ha => ?_, map_zsmul embed c x⟩
        rcases hx a ha with ⟨bx, hbx⟩
        refine ⟨c • bx, ?_⟩
        rw [zsmul_eq_mul, map_mul, map_intCast, hbx, zsmul_eq_mul, mul_assoc] }
  let πFun : EuclideanSpace ℝ (Fin (2 * d)) →+ ℝ² :=
    { toFun := fun v => (EuclideanSpace.equiv (Fin 2) ℝ).symm
        ![√(d : ℝ) * v (idxEquiv d (i₀, 0)), √(d : ℝ) * v (idxEquiv d (i₀, 1))]
      map_zero' := by
        apply (EuclideanSpace.equiv (Fin 2) ℝ).injective
        ext j
        fin_cases j <;> simp
      map_add' := fun u v => by
        apply (EuclideanSpace.equiv (Fin 2) ℝ).injective
        ext j
        fin_cases j <;> simp [mul_add] }
  let π : Λ →+ ℝ² := πFun.comp Λ.subtype.toAddMonoidHom
  have hπ_embed : ∀ (x : K) (hx : embed x ∈ Λ),
      π ⟨embed x, hx⟩ = (EuclideanSpace.equiv (Fin 2) ℝ).symm ![(φ i₀ x).re, (φ i₀ x).im] := by
    intro x hx
    apply (EuclideanSpace.equiv (Fin 2) ℝ).injective
    ext j
    fin_cases j
    · simp [π, πFun, embed, embedFun, Equiv.symm_apply_apply, mul_div_cancel₀ _ hsqrt_ne]
    · simp [π, πFun, embed, embedFun, Equiv.symm_apply_apply, mul_div_cancel₀ _ hsqrt_ne]
  have hπ_norm : ∀ (x : K) (hx : embed x ∈ Λ), ‖π ⟨embed x, hx⟩‖ = ‖φ i₀ x‖ := by
    intro x hx
    rw [hπ_embed x hx]
    have hsq : ‖(EuclideanSpace.equiv (Fin 2) ℝ).symm ![(φ i₀ x).re, (φ i₀ x).im]‖ ^ 2 =
        ‖φ i₀ x‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      have h0 : ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![(φ i₀ x).re, (φ i₀ x).im]) 0 =
          (φ i₀ x).re := rfl
      have h1 : ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![(φ i₀ x).re, (φ i₀ x).im]) 1 =
          (φ i₀ x).im := rfl
      rw [h0, h1, Complex.sq_norm, Complex.normSq_apply]
      ring
    nlinarith [norm_nonneg ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![(φ i₀ x).re, (φ i₀ x).im]),
      norm_nonneg (φ i₀ x)]
  have hπ_inj : Function.Injective π := by
    intro u v huv
    rcases u with ⟨u, x, hx, rfl⟩
    rcases v with ⟨v, y, hy, rfl⟩
    rw [hπ_embed x ⟨x, hx, rfl⟩, hπ_embed y ⟨y, hy, rfl⟩] at huv
    have hc := congr_arg (EuclideanSpace.equiv (Fin 2) ℝ) huv
    simp only [ContinuousLinearEquiv.apply_symm_apply] at hc
    have hre : (φ i₀ x).re = (φ i₀ y).re := congr_fun hc 0
    have him : (φ i₀ x).im = (φ i₀ y).im := congr_fun hc 1
    have hxy : x = y := (φ i₀).injective (Complex.ext hre him)
    exact Subtype.ext (congr_arg embed hxy)
  let ρ : ℝ := (Ideal.absNorm J₀ : ℝ) ^ (-(1 : ℝ) / (2 * (d : ℝ)))
  have habs_real_pos : (0 : ℝ) < Ideal.absNorm J₀ := by exact_mod_cast habs_pos
  have hρ_pos : 0 < ρ := Real.rpow_pos_of_pos habs_real_pos _
  have hρ_lb : ∀ v : Λ, v ≠ 0 → ρ ≤ ‖(v : EuclideanSpace ℝ (Fin (2 * d)))‖ := by
    intro v hv_ne
    rcases v with ⟨v, x, hxJ, rfl⟩
    have hx0 : x ≠ 0 := by
      intro h0
      apply hv_ne
      exact Subtype.ext (by simp [h0])
    have hlow : (Ideal.absNorm J₀ : ℝ)⁻¹ ≤ |(Algebra.norm ℚ x : ℝ)| :=
      inv_ideal_norm_lower K J₀ hJ₀_bot habs_pos hx0 hxJ
    have hamgm := Real.geom_mean_le_arith_mean_weighted Finset.univ
      (fun _ : Fin d => (d : ℝ)⁻¹) (fun i : Fin d => ‖φ i x‖ ^ 2)
      (fun _ _ => by positivity)
      (by simp [Finset.sum_const, mul_inv_cancel₀ hd_real_pos.ne'])
      (fun _ _ => by positivity)
    have hlhs : ∏ i : Fin d, (‖φ i x‖ ^ 2) ^ (d : ℝ)⁻¹ =
        |(Algebra.norm ℚ x : ℝ)| ^ (d : ℝ)⁻¹ := by
      rw [Real.finsetProd_rpow Finset.univ (fun i : Fin d => ‖φ i x‖ ^ 2)
        (fun _ _ => by positivity), hprod_inf x]
    have hrhs : ∑ i : Fin d, (d : ℝ)⁻¹ * ‖φ i x‖ ^ 2 = ‖embed x‖ ^ 2 := by
      rw [← Finset.mul_sum, hnorm_sq x]
    have hrpow : ((Ideal.absNorm J₀ : ℝ)⁻¹) ^ (d : ℝ)⁻¹ ≤ ‖embed x‖ ^ 2 := by
      calc ((Ideal.absNorm J₀ : ℝ)⁻¹) ^ (d : ℝ)⁻¹
          ≤ |(Algebra.norm ℚ x : ℝ)| ^ (d : ℝ)⁻¹ :=
            Real.rpow_le_rpow (by positivity) hlow (by positivity)
        _ = ∏ i : Fin d, (‖φ i x‖ ^ 2) ^ (d : ℝ)⁻¹ := hlhs.symm
        _ ≤ ∑ i : Fin d, (d : ℝ)⁻¹ * ‖φ i x‖ ^ 2 := hamgm
        _ = ‖embed x‖ ^ 2 := hrhs
    have hρsq : ρ ^ 2 = ((Ideal.absNorm J₀ : ℝ)⁻¹) ^ (d : ℝ)⁻¹ := by
      dsimp [ρ]
      rw [← Real.rpow_natCast, ← Real.rpow_mul habs_real_pos.le, Real.inv_rpow habs_real_pos.le,
        ← Real.rpow_neg habs_real_pos.le]
      congr 1
      push_cast
      field_simp [hd_real_pos.ne']
    rw [← hρsq] at hrpow
    by_contra! hlt
    nlinarith [norm_nonneg (embed x), hρ_pos]
  have hρ_inv : ρ⁻¹ = ∏ p ∈ S_Q, (p : ℝ) ^ ((k p : ℝ) / (2 * (e p : ℝ))) := by
    dsimp [ρ]
    rw [neg_div, Real.rpow_neg habs_real_pos.le, inv_inv]
    rw [habsNorm_J₀, Nat.cast_prod]
    have hprod_rpow :
        (∏ p : {p // p ∈ S_Q},
          ((p.1 ^ (k p.1 * ∑ 𝔭 : (Ideal.span {(p.1 : ℤ)}).primesOver (𝓞 F),
            𝔭.1.inertiaDeg ℤ) : ℕ) : ℝ)) ^ (1 / (2 * (d : ℝ))) =
        ∏ p : {p // p ∈ S_Q},
          ((p.1 ^ (k p.1 * ∑ 𝔭 : (Ideal.span {(p.1 : ℤ)}).primesOver (𝓞 F),
            𝔭.1.inertiaDeg ℤ) : ℕ) : ℝ) ^ (1 / (2 * (d : ℝ))) :=
      (Real.finsetProd_rpow Finset.univ _ (fun _ _ => Nat.cast_nonneg _) _).symm
    rw [hprod_rpow, ← Finset.prod_coe_sort S_Q]
    refine Finset.prod_congr rfl fun p _ => ?_
    have hp_pos : (0 : ℝ) < p.1 := by exact_mod_cast (hSQ p.1 p.2).1.pos
    have he_pos : (0 : ℝ) < e p.1 := by exact_mod_cast (hSQ p.1 p.2).2.1
    push_cast
    rw [← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le]
    congr 1
    push_cast
    have hfsum := congr_arg ((↑) : ℕ → ℝ) (hfsum_eq p)
    push_cast at hfsum
    rw [← hfsum]
    have hfsum_ne : (∑ 𝔭 : (Ideal.span {(p.1 : ℤ)}).primesOver (𝓞 F),
        (𝔭.1.inertiaDeg ℤ : ℝ)) ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hfsum
      exact hd_real_pos.ne' hfsum.symm
    field_simp [he_pos.ne', hfsum_ne]
  let toΛ : {β // β ∈ B} → Λ := fun β =>
    ⟨embed β.1, β.1, (hB_prop β.1 β.2).1, rfl⟩
  let S : Finset Λ := B.attach.image toΛ
  have hS_card : S.card = B.card := by
    rw [Finset.card_image_of_injective, Finset.card_attach]
    intro a b hab
    exact Subtype.ext (hembed_inj (congr_arg Subtype.val hab))
  have hS_norm : ∀ v ∈ S, ‖(v : EuclideanSpace ℝ (Fin (2 * d)))‖ ≤ 1 := by
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨⟨β, hβB⟩, _, rfl⟩
    have hnorm_all : ∀ i : Fin d, ‖φ i β‖ = 1 :=
      fun i => cm_norm_one_embedding_norm F K (hB_prop β hβB).2 (φ i)
    have hsq : ‖embed β‖ ^ 2 = 1 := by
      rw [hnorm_sq β]
      simp [hnorm_all, Finset.sum_const, inv_mul_cancel₀ hd_real_pos.ne']
    by_contra! hlt
    nlinarith [norm_nonneg (embed β)]
  have hS_π : ∀ v ∈ S, ‖π v‖ = 1 := by
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨⟨β, hβB⟩, _, rfl⟩
    rw [hπ_norm β ⟨β, (hB_prop β hβB).1, rfl⟩]
    exact cm_norm_one_embedding_norm F K (hB_prop β hβB).2 (φ i₀)
  refine ⟨Λ, ρ, π, S, hρ_pos, hρ_lb, hπ_inj, hS_norm, hS_π, hρ_inv.le, ?_⟩
  rw [hS_card]
  exact hprod_lb.trans hL_card

end H4Proof
end Ideals
section AbsoluteClass

/-!
The ramification and inertia degree formula bounds the number of prime ideals above
each rational prime by the degree of the field. Give those prime ideals distinct
positions. Factoring a nonzero ideal and recording its rational primes at the assigned
positions gives a tuple of positive integers. The tuple recovers the ideal, and its
entries multiply to at most the ideal norm. Summing gives the zeta bound.
-/

open scoped BigOperators
open Ideal NumberField Module UniqueFactorizationMonoid Finset

noncomputable section
namespace SawinTuple

abbrev Atom (F : Type*) [Field F] [NumberField F] :=
  {P : Ideal (𝓞 F) // Prime P}

variable {F : Type*} [Field F] [NumberField F]

def below (P : Atom F) : Nat.Primes := by
  letI : P.1.IsPrime := Ideal.isPrime_of_prime P.2
  letI : NeZero P.1 := ⟨P.2.ne_zero⟩
  exact ⟨(P.1.under ℤ).absNorm, Nat.absNorm_under_prime P.1⟩

def abovePrime (F : Type*) [Field F] [NumberField F] (p : Nat.Primes) :=
  (Ideal.span {(p.1 : ℤ)}).primesOver (𝓞 F)

lemma mem_over (P : Atom F) : P.1 ∈ abovePrime F (below P) :=
  ⟨Ideal.isPrime_of_prime P.2, Int.liesOver_span_absNorm P.1⟩

/-- Each prime above p contributes at least one to the degree formula. -/
def indexOver (p : Nat.Primes) : ↥(abovePrime F p) ↪ Fin (finrank ℚ F) := by
  classical
  let : Fact p.1.Prime := ⟨p.2⟩
  let q : Ideal ℤ := Ideal.span {(p.1 : ℤ)}
  let : q.IsMaximal := inferInstanceAs (Ideal.span {(p.1 : ℤ)}).IsMaximal
  have h : Fintype.card (q.primesOver (𝓞 F)) ≤ finrank ℚ F := calc
    _ = ∑ _ : q.primesOver (𝓞 F), 1 := by simp
    _ ≤ ∑ u : q.primesOver (𝓞 F), u.1.ramificationIdx ℤ * u.1.inertiaDeg ℤ := by
      apply Finset.sum_le_sum
      intro u _
      let : u.1.IsPrime := u.2.1
      exact Nat.mul_pos (by apply Ideal.ramificationIdx_pos) (by apply Ideal.inertiaDeg_pos)
    _ = _ := (Ideal.sum_ramification_inertia_eq_finrank q (𝓞 F)).trans (RingOfIntegers.rank F)
  exact (Fintype.equivFin (q.primesOver (𝓞 F))).toEmbedding.trans (Fin.castLEEmb h)

def label (P : Atom F) : Fin (finrank ℚ F) × Nat.Primes :=
  (indexOver (below P) ⟨P.1, mem_over P⟩, below P)

lemma same_index {p q : Nat.Primes} {A B : Ideal (𝓞 F)}
    (ha : A ∈ abovePrime F p) (hb : B ∈ abovePrime F q) (ep : p = q)
    (ei : indexOver p ⟨A,ha⟩ = indexOver q ⟨B,hb⟩) : A = B := by
  subst q
  exact congrArg Subtype.val ((indexOver p).injective ei)

lemma label_injective : Function.Injective (label (F := F)) := by
  intro A B h
  exact Subtype.ext (same_index (mem_over A) (mem_over B) (congrArg Prod.snd h)
    (congrArg Prod.fst h))

lemma below_le_norm (P : Atom F) : (below P : ℕ) ≤ P.1.absNorm := by
  apply Nat.le_of_dvd
  · exact Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr P.2.ne_zero)
  · exact Int.absNorm_under_dvd_absNorm P.1

def atoms (I : Ideal (𝓞 F)) : Multiset (Atom F) :=
  (normalizedFactors I).attach.map fun p => ⟨p.1, prime_of_normalized_factor _ p.2⟩

lemma atoms_map (I : Ideal (𝓞 F)) :
    (atoms I).map Subtype.val = normalizedFactors I := by
  simp [atoms, Multiset.map_map]

lemma atoms_prod (I : Ideal (𝓞 F)) (hI : I ≠ ⊥) :
    ((atoms I).map Subtype.val).prod = I := by
  rw [atoms_map, Ideal.prod_normalizedFactors_eq_self hI]

def entries {d : ℕ} (m : Multiset (Fin d × Nat.Primes)) (i : Fin d) : Multiset ℕ :=
  (m.filter (fun a => a.1 = i)).map fun a => a.2.1

def column {d : ℕ} (m : Multiset (Fin d × Nat.Primes)) (i : Fin d) : ℕ :=
  (entries m i).prod

lemma entries_count {d : ℕ} (m : Multiset (Fin d × Nat.Primes))
    (i : Fin d) (p : Nat.Primes) : (entries m i).count p.1 = m.count (i,p) := by
  induction m using Multiset.induction_on with
  | empty => simp [entries]
  | cons a m ih =>
    obtain ⟨j,q⟩ := a
    by_cases hi : j = i
    · subst j
      by_cases hp : q = p
      · subst q
        simpa [entries, Multiset.count_cons] using ih
      · have hn : q.1 ≠ p.1 := fun h => hp (Subtype.ext h)
        simpa [entries, Multiset.count_cons, hp, Ne.symm hp, hn, Ne.symm hn] using ih
    · simpa [entries, Multiset.count_cons, hi, Ne.symm hi] using ih

/-- Factoring a coordinate recovers the primes recorded in that position. -/
lemma decode {d : ℕ} (m : Multiset (Fin d × Nat.Primes)) (i : Fin d) :
    normalizedFactors (column m i) = entries m i := by
  apply normalizedFactors_prod_of_prime
  intro n hn
  obtain ⟨a, _, rfl⟩ := Multiset.mem_map.mp hn
  exact a.2.2.prime

lemma column_injective {d : ℕ} : Function.Injective (@column d) := by
  intro u v h
  apply Multiset.ext.mpr
  rintro ⟨i,p⟩
  rw [← entries_count u i p, ← entries_count v i p, ← decode, ← decode, congrFun h i]

lemma column_cons {d : ℕ} (a : Fin d × Nat.Primes)
    (m : Multiset (Fin d × Nat.Primes)) (i : Fin d) :
    column (a ::ₘ m) i = (if a.1 = i then a.2.1 else 1) * column m i := by
  by_cases h : a.1 = i <;> simp [column, entries, h]

lemma column_prod {d : ℕ} (m : Multiset (Fin d × Nat.Primes)) :
    (∏ i, column m i) = (m.map fun a => a.2.1).prod := by
  induction m using Multiset.induction_on with
  | empty => simp [column, entries]
  | cons a m ih =>
    simp only [column_cons, Finset.prod_mul_distrib, ih, Multiset.map_cons, Multiset.prod_cons]
    simp

def tuple (I : Ideal (𝓞 F)) : Fin (finrank ℚ F) → ℕ :=
  column ((atoms I).map label)

lemma tuple_inj : Set.InjOn (tuple (F := F)) {I | I ≠ ⊥} := by
  intro I hi J hj h
  have h1 := column_injective h
  have h2 := Multiset.map_injective label_injective h1
  exact (atoms_prod I hi).symm.trans ((congrArg (fun m : Multiset (Atom F) =>
    (m.map Subtype.val).prod) h2).trans (atoms_prod J hj))

lemma tuple_prod_le (I : Ideal (𝓞 F)) (hI : I ≠ ⊥) :
    (∏ i, tuple I i) ≤ I.absNorm := by
  rw [tuple, column_prod, Multiset.map_map]
  have bound (m : Multiset (Atom F)) :
      (m.map fun P => (below P : ℕ)).prod ≤ (m.map fun P => P.1.absNorm).prod := by
    induction m using Multiset.induction_on with
    | empty => simp
    | cons P m ih => simpa only [Multiset.map_cons, Multiset.prod_cons] using
        Nat.mul_le_mul (below_le_norm P) ih
  apply (bound (atoms I)).trans_eq
  calc
    _ = Ideal.absNorm (((atoms I).map Subtype.val).prod) := by
      rw [map_multiset_prod, Multiset.map_map]
      rfl
    _ = I.absNorm := congrArg (fun J : Ideal (𝓞 F) => J.absNorm) (atoms_prod I hI)

lemma tuple_pos (I : Ideal (𝓞 F)) (i : Fin (finrank ℚ F)) :
    0 < tuple I i := by
  change 0 < (entries _ _).prod
  apply Nat.pos_of_ne_zero
  rw [Ne, Multiset.prod_eq_zero_iff]
  rintro h
  obtain ⟨a, _, e⟩ := Multiset.mem_map.mp h
  exact a.2.2.ne_zero e

lemma tuple_sum (w : ℕ → ℝ) (hw : ∀ n, 0 ≤ w n) (hs : Summable w)
    (d : ℕ) : HasSum (fun a : Fin d → ℕ => ∏ i, w (a i)) ((∑' n, w n) ^ d) := by
  induction d with
  | zero =>
    simp
  | succ d ih =>
    let v (a : Fin d → ℕ) := ∏ i, w (a i)
    have hv : ∀ a, 0 ≤ v a := fun a => Finset.prod_nonneg fun i _ => hw (a i)
    have vv : Summable v := ih.summable
    have hm : Summable (fun x : ℕ × (Fin d → ℕ) => w x.1 * v x.2) :=
      Summable.mul_of_nonneg (f := w) (g := v) hs vv hw hv
    have mixed : HasSum (fun x : ℕ × (Fin d → ℕ) => w x.1 * v x.2)
        ((∑' n, w n) * (∑' n, w n) ^ d) := hs.hasSum.mul ih hm
    rw [pow_succ']
    apply (Fin.consEquiv (fun _ : Fin (d+1) => ℕ)).hasSum_iff.mp
    apply mixed.congr_fun
    rintro ⟨x,a⟩
    change (∏ i : Fin (d+1), w (Fin.consEquiv (fun _ : Fin (d+1) => ℕ) (x,a) i)) = w x * ∏ i, w (a i)
    rw [Fin.prod_univ_succ] <;> rfl

end SawinTuple
end

/-! An absolute class number bound with exponential dependence on degree.
Minkowski gives one small representative per class. The tuple injection of
PR 166358 then bounds their weighted sum, with no residue estimate. -/

namespace SawinClass
open NumberField Module Finset Real SawinTuple Filter
open scoped NumberField nonZeroDivisors

theorem series_bound :
    (∑' n : ℕ, (n:ℝ)^(-(17/16:ℝ))) ≤ 17 := by
  let f (x : ℝ) := x ^ (-(17/16:ℝ))
  have hs : Summable (fun n : ℕ => f n) := Real.summable_nat_rpow.mpr (by norm_num)
  apply le_of_tendsto hs.hasSum.tendsto_sum_nat
  filter_upwards [eventually_ge_atTop 2] with n hn
  obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hb : 1 ≤ b := by omega
  have hb' : (1:ℝ) ≤ b := by exact_mod_cast hb
  have anti : AntitoneOn f (Set.Icc ((1:ℕ):ℝ) b) := by
    intro x hx y _ h
    exact Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le (by norm_num) hx.1) h (by norm_num)
  have comp := anti.sum_le_integral_Ico hb
  rw [Nat.cast_one] at comp
  have away : (0:ℝ) ∉ Set.uIcc 1 (b:ℝ) := by
    rw [Set.uIcc_of_le hb']
    simp
  unfold f at comp
  rw [integral_rpow (Or.inr ⟨by norm_num,away⟩), Real.one_rpow] at comp
  rw [sum_Ico_eq_sub _ hb, sum_range_one] at comp
  rw [sum_range_succ']
  simp only [f, Nat.cast_zero, Real.zero_rpow (by norm_num : -(17/16:ℝ) ≠ 0), add_zero,
    zero_add, Nat.cast_one, Real.one_rpow] at comp ⊢
  rw [show -(17/16:ℝ)+1 = -(1/16) by norm_num, div_eq_mul_inv _ (-(1/16:ℝ)),
    show (-(1/16:ℝ))⁻¹ = -16 by norm_num] at comp
  linarith only [comp, Real.rpow_nonneg (Nat.cast_nonneg (α := ℝ) b) (-(1/16:ℝ))]

theorem small_representatives (K : Type) [Field K] [NumberField K]
    [IsTotallyComplex K] (d : ℕ) (rank : finrank ℚ K = 2*d)
    (disc : √|(discr K : ℝ)| ≤ ((2:ℝ)^127)^d) :
    ∃ a : ClassGroup (𝓞 K) → Ideal (𝓞 K), Function.Injective a ∧
      ∀ c, a c ≠ ⊥ ∧ ((a c).absNorm : ℝ) ≤ ((2:ℝ)^128)^d := by
  choose I eq norm using (exists_ideal_in_class_of_norm_le (K := K))
  refine ⟨fun c => (I c).val, fun i j h => ?_, fun c => ⟨mem_nonZeroDivisors_iff_ne_zero.mp
    (I c).property, (norm c).trans ?_⟩⟩
  · exact (eq i).symm.trans ((congrArg ClassGroup.mk0 (Subtype.ext h : I i = I j)).trans (eq j))
  · have places : InfinitePlace.nrComplexPlaces K = d := by
      have := IsTotallyComplex.finrank K
      omega
    have fac : ((finrank ℚ K).factorial : ℝ) / (finrank ℚ K : ℝ) ^ finrank ℚ K ≤ 1 := by
      have hp : 0 < finrank ℚ K := Module.finrank_pos
      rw [div_le_iff₀ (by positivity), one_mul]
      exact_mod_cast Nat.factorial_le_pow _
    have pi : (4:ℝ) / π ≤ 2 := by rw [div_le_iff₀ Real.pi_pos]; linarith [Real.pi_gt_three]
    rw [places, show (2:ℝ)^128 = 2 * 2^127 by ring, mul_pow]
    refine mul_le_mul (pow_le_pow_left₀ (by positivity) pi _) ?_ (by positivity) (by positivity)
    exact (mul_le_of_le_one_left (by positivity) fac).trans disc

theorem class_bound (K : Type) [Field K] [NumberField K] [IsTotallyComplex K]
    (d : ℕ) (rank : finrank ℚ K = 2*d)
    (disc : √|(discr K : ℝ)| ≤ ((2:ℝ)^127)^d) :
    (classNumber K : ℝ) ≤ ((2:ℝ)^145)^d := by
  classical
  obtain ⟨a,inj,ha⟩ := small_representatives K d rank disc
  let w (n : ℕ) := (n:ℝ)^(-(17/16:ℝ))
  have wn : ∀ n, 0 ≤ w n := fun n => Real.rpow_nonneg (Nat.cast_nonneg n) _
  have ws : Summable w := Real.summable_nat_rpow.mpr (by norm_num)
  let W (x : Fin (finrank ℚ K) → ℕ) := ∏ i, w (x i)
  have hw : ∀ x, 0 ≤ W x := fun x => Finset.prod_nonneg fun i _ => wn _
  have sum := tuple_sum w wn ws (finrank ℚ K)
  let e (c : ClassGroup (𝓞 K)) := tuple (a c)
  have he : Function.Injective e := fun i j h => inj (tuple_inj (ha i).1 (ha j).1 h)
  have each (c : ClassGroup (𝓞 K)) : (((2:ℝ)^136)^d)⁻¹ ≤ W (e c) := by
    have pos : 0 < ∏ i, tuple (a c) i := Finset.prod_pos fun i _ => tuple_pos _ _
    have le : ((∏ i, tuple (a c) i : ℕ) : ℝ) ≤ ((2:ℝ)^128)^d :=
      (Nat.cast_le.mpr (tuple_prod_le _ (ha c).1)).trans (ha c).2
    change _ ≤ ∏ i, (tuple (a c) i : ℝ)^(-(17/16:ℝ))
    rw [Real.finsetProd_rpow _ _ (fun _ _ => Nat.cast_nonneg _) _, ← Nat.cast_prod]
    refine le_trans ?_ (Real.rpow_le_rpow_of_nonpos (by exact_mod_cast pos) le (by norm_num))
    rw [Real.rpow_neg (by positivity), ← Real.rpow_natCast_mul (by positivity),
      ← Real.rpow_natCast_mul (by norm_num), ← pow_mul, ← Real.rpow_natCast]
    exact le_of_eq (by push_cast; ring_nf)
  have total : (classNumber K : ℝ) * (((2:ℝ)^136)^d)⁻¹ ≤ (17:ℝ)^(2*d) := by
    calc
      _ = ∑ _ : ClassGroup (𝓞 K), (((2:ℝ)^136)^d)⁻¹ := by simp [classNumber]
      _ ≤ ∑ c, W (e c) := Finset.sum_le_sum fun i _ => each i
      _ = ∑ x ∈ univ.image e, W x := (Finset.sum_image he.injOn).symm
      _ ≤ ∑' x, W x := sum.summable.sum_le_tsum _ (fun i _ => hw i)
      _ = (∑' n, w n) ^ finrank ℚ K := sum.tsum_eq
      _ ≤ _ := by rw [rank]; exact pow_le_pow_left₀ (tsum_nonneg wn) series_bound _
  rw [← div_eq_mul_inv, div_le_iff₀ (by positivity), pow_mul, ← mul_pow] at total
  exact total.trans (pow_le_pow_left₀ (by positivity) (by norm_num) _)

end SawinClass
end AbsoluteClass
section ComplexExtension
open NumberField

namespace OMA.SawinLocal

/-- In relative degree two, two distinct primes above a base prime exhaust its fiber. -/
theorem two_primes_over_card {F K : Type*} [Field F] [Field K]
    [NumberField F] [NumberField K] [Algebra F K] (hdeg : Module.finrank F K = 2)
    (P : Ideal (𝓞 F)) [P.IsPrime] (Q R : P.primesOver (𝓞 K)) (hQR : Q ≠ R) :
    Nat.card (P.primesOver (𝓞 K)) = 2 := by
  classical
  let : Fintype (P.primesOver (𝓞 K)) := (Algebra.QuasiFinite.finite_primesOver P).fintype
  have total := Ideal.sum_ramification_inertia_eq_finrank P (𝓞 K)
  rw [← IsFractionRing.finrank_eq (𝓞 F) F (𝓞 K) K, hdeg] at total
  have upper : Fintype.card (P.primesOver (𝓞 K)) ≤ 2 := calc
    _ = ∑ _ : P.primesOver (𝓞 K), 1 := by simp
    _ ≤ ∑ q : P.primesOver (𝓞 K), q.1.ramificationIdx (𝓞 F) * q.1.inertiaDeg (𝓞 F) :=
      Finset.sum_le_sum fun q _ => Nat.mul_pos (Ideal.ramificationIdx_pos q.1 (𝓞 F))
        (Ideal.inertiaDeg_pos q.1 (𝓞 F))
    _ = 2 := total
  have lower : 1 < Fintype.card (P.primesOver (𝓞 K)) := Fintype.one_lt_card_iff.mpr ⟨Q, R, hQR⟩
  rw [Nat.card_eq_fintype_card]
  omega

end OMA.SawinLocal

/- A separable residue root separates two primes by the quadratic involution.
This argument does not require the integral order to be monogenic. -/
namespace SawinSplitting

theorem distinct_primes_of_quadratic_root
    {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    (p : Ideal A) [Nonempty (p.primesOver B)] (σ : B ≃ₐ[A] B)
    (s t a : A) (w : B)
    (hw : w^2 - algebraMap A B s*w + algebraMap A B t = 0)
    (hs : σ w = algebraMap A B s-w)
    (ha : a^2-s*a+t ∈ p) (hsep : 2*a-s ∉ p) :
    ∃ P Q : p.primesOver B, P ≠ Q := by
  classical
  let P := Classical.choice (inferInstance : Nonempty (p.primesOver B))
  let Q : p.primesOver B := ⟨P.val.comap σ.toAlgHom, Ideal.IsPrime.comap _,
    Ideal.comap_liesOver (p := p) (Q := P.val) σ.toAlgHom⟩
  refine ⟨P,Q,fun eqn => ?_⟩
  have fixed (x : B) (hx : x ∈ P.val) : σ x ∈ P.val := by
    change x ∈ Q.val
    rwa [← eqn]
  let S := algebraMap A B s
  let D := algebraMap A B a
  have prod : (w-D)*(w-(S-D)) ∈ P.val := by
    have h := (Ideal.mem_of_liesOver P.val p _).mp ha
    apply (P.val.neg_mem_iff).mp
    convert h using 1
    dsimp [S,D]
    simp only [map_add,map_sub,map_mul,map_pow]
    linear_combination -hw
  have both : w-D ∈ P.val ∧ w-(S-D) ∈ P.val := by
    rcases P.property.1.mem_or_mem prod with h | h
    · refine ⟨h,?_⟩
      have hh := P.val.neg_mem (fixed _ h)
      rw [map_sub,hs,show σ D = D from σ.commutes a] at hh
      convert hh using 1
      dsimp [S,D]
      ring
    · refine ⟨?_,h⟩
      have hh := P.val.neg_mem (fixed _ h)
      rw [map_sub,map_sub,hs,show σ S = S from σ.commutes s,show σ D = D from σ.commutes a] at hh
      convert hh using 1
      dsimp [S,D]
      ring
  apply hsep
  apply (Ideal.mem_of_liesOver P.val p _).mpr
  convert P.val.sub_mem both.2 both.1 using 1
  dsimp [S,D]
  simp only [map_sub,map_mul,map_ofNat]
  ring

end SawinSplitting
namespace OMA.SawinAdjoinI

open NumberField Polynomial

universe u

/-- A totally real number field has a totally complex quadratic extension generated by
an algebraic integer with square minus one. Its nontrivial involution negates that integer. -/
theorem exists_quadratic_i (F : Type u) [Field F] [NumberField F] [IsTotallyReal F] :
    ∃ (K : Type u) (_ : Field K) (_ : CharZero K) (_ : NumberField K) (_ : Algebra F K)
        (_ : Algebra.IsQuadraticExtension F K) (_ : IsTotallyComplex K)
        (i : K) (σ : K ≃ₐ[F] K),
      i^2 = -1 ∧ IsIntegral ℤ i ∧ Algebra.adjoin F {i} = ⊤ ∧
      σ i = -i ∧ ∀ z, σ (σ z) = z := by
  classical
  let w := Classical.arbitrary (InfinitePlace F)
  let e : F →+* ℝ := InfinitePlace.embedding_of_isReal (IsTotallyReal.isReal w)
  have hnr : Fact (∀ x : F, x ^ 2 ≠ (-1 : F) + 0 * x) := ⟨by
    intro x hx
    have h := congrArg e hx
    simp at h
    nlinarith [sq_nonneg (e x)]⟩
  let K := QuadraticAlgebra F (-1) 0
  let : Field K := inferInstanceAs (Field (QuadraticAlgebra F (-1) 0))
  let : NumberField K := NumberField.of_module_finite F K
  have hdeg : Algebra.IsQuadraticExtension F K :=
    { finrank_eq_two' := QuadraticAlgebra.finrank_eq_two (-1 : F) 0 }
  let i : K := QuadraticAlgebra.omega
  have hi : i^2 = -1 := by
    change QuadraticAlgebra.omega ^ 2 = (-1 : QuadraticAlgebra F (-1) 0)
    simp [pow_two,QuadraticAlgebra.omega_mul_omega_eq_algebraMap]
  have hcomplex : IsTotallyComplex K := ⟨fun place => by
    apply InfinitePlace.not_isReal_iff_isComplex.mp
    intro hreal
    let emb := InfinitePlace.embedding_of_isReal hreal
    have bad := congrArg emb hi
    simp at bad
    nlinarith [sq_nonneg (emb i)]⟩
  let σ : K ≃ₐ[F] K :=
    { toFun := star
      invFun := star
      left_inv := star_involutive
      right_inv := star_involutive
      map_mul' := fun x y => by rw [star_mul,mul_comm]
      map_add' := star_add
      commutes' := fun t => by
        change star (⟨t,0⟩ : QuadraticAlgebra F (-1) 0) = ⟨t,0⟩
        simp }
  refine ⟨K, inferInstance, inferInstance, inferInstance, inferInstance, hdeg, hcomplex,
    i, σ, hi, ?_, ?_, ?_, star_involutive⟩
  · refine ⟨(X^2+C 1 : ℤ[X]),monic_X_pow_add_C _ (by decide),?_⟩
    simp [hi]
  · apply top_unique
    rintro ⟨x,y⟩ _
    rw [QuadraticAlgebra.mk_eq_add_smul_omega]
    exact (Algebra.adjoin F {i}).add_mem ((Algebra.adjoin F {i}).algebraMap_mem _)
      ((Algebra.adjoin F {i}).smul_mem (Algebra.subset_adjoin (Set.mem_singleton _)) _)
  · change star (QuadraticAlgebra.omega : QuadraticAlgebra F (-1) 0) = -QuadraticAlgebra.omega
    apply QuadraticAlgebra.ext <;> simp

end OMA.SawinAdjoinI

/- A quadratic extension obtained by adjoining i to a number field containing
√3 has trivial relative different. Derivatives at two primitive integral roots
put 2 and 3 in the different, and the absolute discriminant follows. -/
namespace OMA.SawinLocal
open NumberField Polynomial
open scoped NumberField

variable {F K : Type*} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]

omit [NumberField F] [NumberField K] in
private theorem adjoin_of_not_fixed (deg : Module.finrank F K = 2) (σ : K ≃ₐ[F] K)
    (x : K) (hx : σ x ≠ x) : Algebra.adjoin F {x} = ⊤ := by
  have prime : (Module.finrank F K).Prime := by rw [deg]; decide
  apply ((Subalgebra.isSimpleOrder_of_finrank_prime F K prime).eq_bot_or_eq_top
    (Algebra.adjoin F {x})).resolve_left
  intro h
  have hmem : x ∈ Algebra.adjoin F ({x} : Set K) := Algebra.subset_adjoin (by simp)
  rw [h] at hmem
  obtain ⟨y,rfl⟩ := Algebra.mem_bot.mp hmem
  exact hx (σ.commutes y)

private theorem derivative_mem (x : 𝓞 K) (primitive : Algebra.adjoin F {(x : K)} = ⊤)
    (f : (𝓞 F)[X]) (ann : aeval x f = 0) :
    aeval x (derivative f) ∈ differentIdeal (𝓞 F) (𝓞 K) := by
  have h := aeval_derivative_mem_differentIdeal (𝓞 F) F K x primitive
  obtain ⟨g,rfl⟩ := minpoly.isIntegrallyClosed_dvd (Algebra.IsIntegral.isIntegral x) ann
  rw [derivative_mul,map_add,map_mul,map_mul,minpoly.aeval,zero_mul,add_zero]
  exact Ideal.mul_mem_right _ _ h

theorem cm_different_eq_top (deg : Module.finrank F K = 2)
    (a : F) (ha : a^2=3) (i : K) (hi : i^2 = -1)
    (σ : K ≃ₐ[F] K) (hσ : σ i = -i) : differentIdeal (𝓞 F) (𝓞 K) = ⊤ := by
  let t := algebraMap F K a
  have ht : t^2=3 := by simpa only [t,map_pow,map_ofNat] using congrArg (algebraMap F K) ha
  have ti : t ≠ 0 := by intro hz; rw [hz] at ht; norm_num at ht
  have ii : i ≠ 0 := by intro hz; rw [hz] at hi; norm_num at hi
  have iprim := adjoin_of_not_fixed deg σ i (by
    intro h
    apply ii
    rw [hσ] at h
    linear_combination -h / 2)
  have iint : IsIntegral ℤ i := by
    refine ⟨(X^2 - C (-1) : ℤ[X]), monic_X_pow_sub_C _ (by decide), ?_⟩
    simp [hi]
  let j : 𝓞 K := ⟨i,iint⟩
  have hj : j^2 = -1 := Subtype.ext hi
  have hderj : 2*j ∈ differentIdeal (𝓞 F) (𝓞 K) := by
    have h := derivative_mem (F:=F) j iprim (X^2+1) (by simp [hj])
    simpa [derivative_pow,map_ofNat] using h
  let D := differentIdeal (𝓞 F) (𝓞 K)
  have two : (2 : 𝓞 K) ∈ D := by
    convert D.mul_mem_right (-j) hderj using 1
    linear_combination 2*hj
  have hr : (i*t)^2 = -3 := by rw [mul_pow,hi,ht]; norm_num
  let u := (1+i*t)/2
  have hu : u^2 = u-1 := by dsimp [u]; linear_combination hr / 4
  have huInt : IsIntegral ℤ u := by
    refine ⟨(X^2-(X-C 1) : ℤ[X]), monic_X_pow_sub (by rw [degree_X_sub_C]; norm_num), ?_⟩
    simp [hu]
  let w : 𝓞 K := ⟨u,huInt⟩
  have hw : w^2=w-1 := Subtype.ext hu
  have uprim := adjoin_of_not_fixed deg σ u (by
    intro h
    apply mul_ne_zero ii ti
    dsimp [u,t] at h ⊢
    simp only [map_div₀,map_add,map_one,map_mul,hσ,AlgEquiv.commutes,map_ofNat] at h
    linear_combination -h)
  have hderw : 2*w-1 ∈ D := by
    have h := derivative_mem (F:=F) w uprim (X^2-X+1) (by simp [hw])
    simpa [derivative_pow,map_ofNat] using h
  have three : (3 : 𝓞 K) ∈ D := by
    convert D.mul_mem_right (-(2*w-1)) hderw using 1
    linear_combination 4*hw
  apply D.eq_top_iff_one.mpr
  convert D.sub_mem three two using 1
  norm_num

theorem cm_discriminant (deg : Module.finrank F K = 2)
    (a : F) (ha : a^2=3) (i : K) (hi : i^2 = -1)
    (σ : K ≃ₐ[F] K) (hσ : σ i = -i) :
    (discr K).natAbs = (discr F).natAbs^2 := by
  simpa [cm_different_eq_top deg a ha i hi σ hσ,deg] using
    natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow F (𝓞 F) K (𝓞 K)

end OMA.SawinLocal
namespace WideSplitting
open NumberField
open scoped NumberField

theorem odd_root (selected : List ℕ) (prime : ∀ p ∈ selected, p.Prime ∧ p % 4 = 1)
    {F : Type*} [Field F] [NumberField F] {p : ℕ}
    (hp : p ∈ selected) (hodd : p ≠ 2)
    (radicals : ∀ q ∈ ([3,5,7] : List ℕ), ∃ t : F, t^2 = q)
    (P : Ideal (𝓞 F)) [P.IsPrime] [P.LiesOver (Ideal.span {(p : ℤ)})]
    (bound : P.inertiaDeg ℤ ≤ 2) :
    ∃ a : 𝓞 F, a^2+1 ∈ P ∧ 2*a ∉ P := by
  classical
  have pr : p.Prime := (prime p hp).1
  let : NeZero p := ⟨pr.ne_zero⟩
  let pI : Ideal ℤ := Ideal.span {(p : ℤ)}
  have pprime : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp pr
  let : pI.IsPrime := (Ideal.span_singleton_prime pprime.ne_zero).mpr pprime
  let : pI.IsMaximal := (inferInstance : pI.IsPrime).isMaximal (by simp [pI,pr.ne_zero])
  let : P.IsMaximal := Ideal.isMaximal_of_isIntegral_of_isMaximal_comap (R:=ℤ) P (by
    change (P.under ℤ).IsMaximal
    rw [← Ideal.over_def P pI]
    infer_instance)
  let := Ideal.Quotient.field P
  have card := Ideal.absNorm_eq_pow_inertiaDeg' P pr
  change Nat.card (𝓞 F ⧸ P) = p ^ pI.inertiaDeg' P at card
  rw [Ideal.inertiaDeg'_eq_inertiaDeg pI P] at card
  let := Nat.finite_of_card_ne_zero (card ▸ pow_ne_zero _ pr.ne_zero)
  let := Fintype.ofFinite (𝓞 F ⧸ P)
  have mod4 : (p^(P.inertiaDeg ℤ))%4 ≠ 3 := by
    rw [Nat.pow_mod,(prime p hp).2,one_pow]
    decide
  have fieldCard : Fintype.card (𝓞 F ⧸ P) = p^(P.inertiaDeg ℤ) := Nat.card_eq_fintype_card.symm.trans card
  have can : IsSquare (-1 : 𝓞 F ⧸ P) := FiniteField.isSquare_neg_one_iff.mpr (by
    rwa [fieldCard])
  obtain ⟨x,hx⟩ := can
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
  have ha : a^2+1 ∈ P := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [map_add,map_pow,map_one,pow_two,← hx,neg_add_cancel]
  have a_unit : a ∉ P := by
    intro h
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr h,zero_mul] at hx
    exact one_ne_zero (neg_eq_zero.mp hx)
  have two_unit : (2:𝓞 F) ∉ P := by
    intro h
    have z : (2:ℤ) ∈ pI := (Ideal.mem_of_liesOver P pI (2:ℤ)).mpr (by simpa using h)
    have div : p ∣ 2 := by exact_mod_cast (Ideal.mem_span_singleton.mp z)
    exact ((Nat.dvd_prime Nat.prime_two).mp div).elim pr.ne_one hodd
  exact ⟨a,ha,fun h => (Ideal.IsPrime.mem_or_mem inferInstance h).elim two_unit a_unit⟩

end WideSplitting

namespace WideSplitting
open NumberField Polynomial OMA.SawinLocal
open scoped NumberField

/-- Every prime in Sawin's prescribed list splits in the quadratic extension
obtained by adjoining a square root of minus one. The real field's small
inertia degrees and the specified square roots are the only local inputs. -/
theorem all_primes_split (selected : List ℕ) (prime : ∀ p ∈ selected, p.Prime ∧ p % 4 = 1)
    {F K : Type*} [Field F] [NumberField F]
    [Field K] [NumberField K] [Algebra F K] (deg : Module.finrank F K=2)
    (radicals : ∀ q ∈ ([3,5,7] : List ℕ), ∃ t : F, t^2=q)
    (i : K) (hi : i^2 = -1) (σ : K ≃ₐ[F] K) (hs : σ i = -i)
    {p : ℕ} (hp : p ∈ selected) (P : Ideal (𝓞 F)) [P.IsPrime]
    [P.LiesOver (Ideal.span {(p:ℤ)})] (bound : P.inertiaDeg ℤ ≤ 2) :
    Nat.card (P.primesOver (𝓞 K))=2 := by
  let τ := RingOfIntegers.mapAlgEquiv (k:=F) σ
  suffices h : ∃ P₁ P₂ : P.primesOver (𝓞 K), P₁ ≠ P₂ by
    obtain ⟨P₁,P₂,hne⟩ := h
    exact two_primes_over_card deg P P₁ P₂ hne
  have dyadic : p ≠ 2 := by
    have := (prime p hp).2
    omega
  · obtain ⟨a,ha,hn⟩ := odd_root selected prime hp dyadic radicals P bound
    have intI : IsIntegral ℤ i := by
      refine ⟨(X^2+C 1 : ℤ[X]), monic_X_pow_add_C _ (by decide), ?_⟩
      simp [hi]
    let j : 𝓞 K := ⟨i,intI⟩
    have hj : j^2+1=0 := by
      apply Subtype.ext
      change i^2+1=0
      rw [hi,neg_add_cancel]
    have hτ : τ j = -j := Subtype.ext hs
    apply SawinSplitting.distinct_primes_of_quadratic_root P τ 0 1 a j
    · simpa using hj
    · simpa using hτ
    · simpa using ha
    · simpa using hn

end WideSplitting
namespace WideSplitting
open NumberField
open scoped NumberField
universe u

theorem cm_for_real_field (selected : List ℕ) (prime : ∀ p ∈ selected, p.Prime ∧ p % 4 = 1)
    (F : Type u) [Field F] [NumberField F] [IsTotallyReal F]
    (radicals : ∀ q ∈ ([3,5,7] : List ℕ), ∃ t : F, t^2=q)
    (inertia : ∀ p ∈ selected, ∀ P ∈ (Ideal.span {(p:ℤ)}).primesOver (𝓞 F),
      P.inertiaDeg ℤ ≤ 2) :
    ∃ (K : Type u) (_ : Field K) (_ : CharZero K) (_ : NumberField K) (_ : IsTotallyComplex K)
      (_ : Algebra F K) (_ : Algebra.IsQuadraticExtension F K),
      |(discr K : ℝ)| / |(discr F : ℝ)| = |(discr F : ℝ)| ∧
      ∀ p ∈ selected, ∀ P ∈ (Ideal.span {(p:ℤ)}).primesOver (𝓞 F),
        Nat.card (P.primesOver (𝓞 K))=2 := by
  classical
  obtain ⟨K, fld, ch, nf, alg, quad, cm, i, σ, hi, _, _, hs, _⟩ :=
    OMA.SawinAdjoinI.exists_quadratic_i F
  obtain ⟨a,ha⟩ := radicals 3 (by decide)
  have d := Algebra.IsQuadraticExtension.finrank_eq_two F K
  have disc := OMA.SawinLocal.cm_discriminant d a ha i hi σ hs
  have eqr : |(discr K : ℝ)| = |(discr F : ℝ)|^2 := by
    simpa only [Nat.cast_pow, Nat.cast_natAbs,Int.cast_abs] using congrArg (fun n : ℕ => (n:ℝ)) disc
  have pos : (discr F : ℝ) ≠ 0 := by exact_mod_cast discr_ne_zero F
  refine ⟨K,fld,ch,nf,cm,alg,quad,?_,?_⟩
  · rw [eqr, sq, mul_div_cancel_right₀ _ (abs_ne_zero.mpr pos)]
  · intro p hp P hP
    let : P.IsPrime := hP.1
    let : P.LiesOver (Ideal.span {(p:ℤ)}) := hP.2
    exact all_primes_split selected prime d radicals i hi σ hs hp P (inertia p hp P hP)

end WideSplitting
end ComplexExtension
section Fibers
namespace SawinNormFibers
open scoped nonZeroDivisors NumberField
open NumberField
open scoped NumberField BigOperators
open NumberField NumberField.Units

theorem sawin_unit_squares (F : Type) [Field F] [NumberField F] :
    ∃ S : Finset (𝓞 F)ˣ, S.card ≤ 2^(Module.finrank ℚ F) ∧
      ∀ x : (𝓞 F)ˣ, ∃ a ∈ S, ∃ y : (𝓞 F)ˣ, x=a*y^2 := by
  classical
  obtain ⟨g,hg⟩ := IsCyclic.exists_generator (α := torsion F)
  let parity (k : ℤ) : Fin 2 := if k%2=0 then 0 else 1
  have split (u : (𝓞 F)ˣ) (k : ℤ) :
      u^k = u^(parity k).val*(u^(k/2))^2 := by
    rw [← zpow_natCast u (parity k).val,←zpow_natCast (u^(k/2)) 2, ←zpow_mul, ←zpow_add]
    congr 1
    dsimp [parity]; split <;> simp_all <;> omega
  let rep (p : Fin 2 × (Fin (rank F) → Fin 2)) : (𝓞 F)ˣ :=
    (g.val)^p.1.val * ∏ i, (fundSystem F i)^(p.2 i).val
  refine ⟨Finset.univ.image rep,Finset.card_image_le.trans ?_,?_⟩
  · have r : rank F + 1 ≤ Module.finrank ℚ F := by
      unfold rank
      have h := InfinitePlace.card_add_two_mul_card_eq_rank F
      have c := InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces F
      have pos := Module.finrank_pos (R := ℚ) (M := F)
      omega
    simp only [Finset.card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_fun]
    rw [mul_comm,← pow_succ]
    exact Nat.pow_le_pow_right (by decide) r
  · intro x
    obtain ⟨⟨z,e⟩,hx,_⟩ := exist_unique_eq_mul_prod F x
    obtain ⟨j,hj⟩ := hg z
    let p : Fin 2 × (Fin (rank F) → Fin 2) := (parity j,fun i => parity (e i))
    refine ⟨rep p,Finset.mem_image_of_mem _ (Finset.mem_univ _),
        g.val^(j/2) * ∏ i, (fundSystem F i)^(e i / 2),?_⟩
    have zz : z.val = g.val^j := congrArg Subtype.val hj.symm
    rw [hx]; change z.val * (∏ i, fundSystem F i ^ e i) = _
    rw [zz,split _ j]; simp_rw [split (fundSystem F _) (e _)]
    rw [Finset.prod_mul_distrib,Finset.prod_pow,mul_pow]
    dsimp [rep,p]
    exact mul_mul_mul_comm _ _ _ _


open scoped nonZeroDivisors NumberField
open NumberField FractionalIdeal

theorem sawin_principal (F K : Type) [Field F] [NumberField F] [Field K] [NumberField K]
    [Algebra F K] (I J : (Ideal (𝓞 K))⁰) (hc : ClassGroup.mk0 I = ClassGroup.mk0 J)
    (hn : Ideal.relNorm (𝓞 F) I.val = Ideal.relNorm (𝓞 F) J.val) :
    ∃ b : K, b ≠ 0 ∧ spanSingleton (𝓞 K)⁰ b * I.val = (J.val : FractionalIdeal (𝓞 K)⁰ K) ∧
      ∃ u : (𝓞 F)ˣ, Algebra.norm F b = algebraMap (𝓞 F) F (u : 𝓞 F) := by
  obtain ⟨x,y,hx,hy,h⟩ := ClassGroup.mk0_eq_mk0_iff.mp hc
  have hy' : y ∈ (𝓞 K)⁰ := mem_nonZeroDivisors_iff_ne_zero.mpr hy
  let b := IsLocalization.mk' K x ⟨y,hy'⟩
  have byx : b=algebraMap (𝓞 K) K x / algebraMap (𝓞 K) K y := IsFractionRing.mk'_eq_div _
  have xi : Function.Injective (algebraMap (𝓞 K) K) := RingOfIntegers.coe_injective
  have nz (t : 𝓞 K) (ht : t ≠ 0) : algebraMap (𝓞 K) K t ≠ 0 := fun eq => ht (xi (eq.trans (map_zero _).symm))
  refine ⟨b,by rw [byx]; exact div_ne_zero (nz x hx) (nz y hy),
    (FractionalIdeal.mk'_mul_coeIdeal_eq_coeIdeal K hy').mpr h,?_⟩
  let N := Algebra.intNorm (𝓞 F) (𝓞 K)
  have jnz : Ideal.relNorm (𝓞 F) J.val ≠ 0 :=
    fun eq => mem_nonZeroDivisors_iff_ne_zero.mp J.property (Ideal.relNorm_eq_bot_iff.mp eq)
  have eq : Ideal.span {N x} * Ideal.relNorm (𝓞 F) J.val = Ideal.span {N y} * Ideal.relNorm (𝓞 F) J.val := by
    simpa [N,hn] using congrArg (Ideal.relNorm (𝓞 F)) h
  have assoc := Ideal.span_singleton_eq_span_singleton.mp (mul_right_cancel₀ jnz eq)
  obtain ⟨u,hu⟩ := assoc.symm
  refine ⟨u,?_⟩
  have bridge (z : 𝓞 K) : Algebra.norm F (algebraMap (𝓞 K) K z) = algebraMap (𝓞 F) F (N z) := by
    exact (Algebra.algebraMap_intNorm (L := K) ..).symm
  rw [byx,div_eq_mul_inv,map_mul,Algebra.norm_inv,bridge,bridge,←hu,map_mul]
  have fnz : algebraMap (𝓞 F) F (N y) ≠ 0 := by
    rw [←bridge]; exact fun h => hy ((Algebra.norm_eq_zero_iff.mp h) |> fun h => xi (h.trans (map_zero _).symm))
  field_simp


open scoped Classical NumberField nonZeroDivisors
open NumberField FractionalIdeal Finset

theorem sawin_heavy {A B : Type*} [Fintype A] [Fintype B] [Nonempty A]
    (f : A → B) : ∃ a : A, Fintype.card A ≤ Fintype.card B * Fintype.card {i // f i = f a} := by
  classical
  let size (b : B) := (Finset.univ.filter (fun i : A => f i=b)).card
  obtain ⟨a,_,ha⟩ := Finset.exists_max_image (Finset.univ : Finset A) (fun i => size (f i)) Finset.univ_nonempty
  have bound (b : B) : size b ≤ size (f a) := by
    by_cases h : ∃ i, f i=b
    · obtain ⟨i,rfl⟩ := h; exact ha i (Finset.mem_univ _)
    · have : ∀ i, f i ≠ b := fun i hi => h ⟨i,hi⟩
      simp [size,this]
  refine ⟨a,?_⟩
  have eq : Fintype.card A = ∑ b : B, size b := Finset.card_eq_sum_card_fiberwise (by simp)
  rw [eq,Fintype.card_subtype]
  simpa [size] using Finset.sum_le_sum (s := (Finset.univ : Finset B)) (fun i _ => bound i)

theorem sawin_span_unit (F K : Type) [Field F] [NumberField F] [Field K] [NumberField K]
    [Algebra F K] (u : (𝓞 F)ˣ) : spanSingleton (𝓞 K)⁰ (algebraMap F K (algebraMap (𝓞 F) F (u:𝓞 F)))=1 := by
  let v : (𝓞 K)ˣ := Units.map (algebraMap (𝓞 F) (𝓞 K)) u
  have eq : algebraMap F K (algebraMap (𝓞 F) F (u:𝓞 F)) = algebraMap (𝓞 K) K (v : 𝓞 K) := by
    change _ = algebraMap (𝓞 K) K (algebraMap (𝓞 F) (𝓞 K) (u:𝓞 F))
    rw [←IsScalarTower.algebraMap_apply, ←IsScalarTower.algebraMap_apply]
  rw [eq,← coeIdeal_span_singleton,Ideal.span_singleton_eq_top.mpr v.isUnit]
  rfl

theorem sawin_factor_units (F K : Type) [Field F] [NumberField F] [Field K] [NumberField K]
    [Algebra F K] [Algebra.IsQuadraticExtension F K] {I J : Ideal (𝓞 K)} (b : K)
    (nz : b ≠ 0) (eq : spanSingleton (𝓞 K)⁰ b * I = (J : FractionalIdeal (𝓞 K)⁰ K))
    (a y : (𝓞 F)ˣ) (hn : Algebra.norm F b = algebraMap (𝓞 F) F (a*y^2 : (𝓞 F)ˣ)) :
    ∃ t : K, t ≠ 0 ∧ spanSingleton (𝓞 K)⁰ t * I = (J : FractionalIdeal (𝓞 K)⁰ K) ∧
      Algebra.norm F t = algebraMap (𝓞 F) F (a : 𝓞 F) := by
  let v := algebraMap (𝓞 F) F ((y⁻¹ : (𝓞 F)ˣ) : 𝓞 F)
  have vu : IsUnit v := (y⁻¹).isUnit.map _
  refine ⟨algebraMap F K v * b,mul_ne_zero (vu.map (algebraMap F K)).ne_zero nz,?_,?_⟩
  · rw [←spanSingleton_mul_spanSingleton, sawin_span_unit F K y⁻¹,one_mul,eq]
  · rw [map_mul,Algebra.norm_algebraMap,Algebra.IsQuadraticExtension.finrank_eq_two F K,hn]
    dsimp [v]
    let φ := (algebraMap (𝓞 F) F).toMonoidHom.comp (Units.coeHom (𝓞 F))
    change (φ y⁻¹)^2 * φ (a*y^2)=φ a
    rw [←map_pow,←map_mul]; apply congrArg φ; simp [mul_comm, mul_assoc]


open scoped NumberField nonZeroDivisors
open NumberField FractionalIdeal

theorem sawin_signs (F K : Type) [Field F] [NumberField F] [Field K] [NumberField K]
    [Algebra F K] [Algebra.IsQuadraticExtension F K] {D : Type*} [Fintype D] (s : D)
    (I : Ideal (𝓞 K)) (J : D → Ideal (𝓞 K)) (inj : Function.Injective J)
    (t : D → K) (nz : ∀ j, t j ≠ 0)
    (moves : ∀ j, spanSingleton (𝓞 K)⁰ (t j) * I = (J j : FractionalIdeal (𝓞 K)⁰ K))
    (norm : ∀ j, Algebra.norm F (t j) = Algebra.norm F (t s)) :
    ∃ B : Finset K, 2*Fintype.card D = B.card ∧
      ∀ β ∈ B, (∀ a ∈ J s, ∃ b : 𝓞 K, algebraMap (𝓞 K) K b = β * algebraMap (𝓞 K) K a) ∧
        Algebra.norm F β=1 := by
  classical
  let q (p : D × Bool) := (if p.2 then -1 else 1 : K) * (t p.1 / t s)
  have signspan (b : Bool) : spanSingleton (𝓞 K)⁰ (if b then -1 else 1 : K)=1 := by
    cases b
    · simp [spanSingleton_one]
    · change spanSingleton (𝓞 K)⁰ (-1 : K) = 1
      rw [show (-1 : K)=algebraMap (𝓞 K) K (-1) by simp,←coeIdeal_span_singleton,
          Ideal.span_singleton_eq_top.mpr (by simp)]
      rfl
  have scale (p : D × Bool) : spanSingleton (𝓞 K)⁰ (q p) * (J s : FractionalIdeal (𝓞 K)⁰ K) = J p.1 := by
    dsimp [q]
    rw [←spanSingleton_mul_spanSingleton, signspan,one_mul, ←moves s,←mul_assoc,
      spanSingleton_mul_spanSingleton,div_mul_cancel₀ _ (nz s),moves]
  have qi : Function.Injective q := by
    intro u v eq
    have eq' := (scale u).symm.trans ((congrArg (fun b => spanSingleton (𝓞 K)⁰ b * (J s : FractionalIdeal (𝓞 K)⁰ K)) eq).trans (scale v))
    have same := inj (FractionalIdeal.coeIdeal_inj.mp eq')
    apply Prod.ext same
    obtain ⟨i,b⟩ := u; obtain ⟨j,c⟩ := v
    change i=j at same; subst j
    have ne := div_ne_zero (nz i) (nz s)
    cases b <;> cases c <;> simp_all [q,neg_eq_self]
    exact (div_ne_zero (nz i) (nz s)) (neg_eq_self.mp eq.symm)
  refine ⟨Finset.univ.image q,by rw [Finset.card_image_of_injective _ qi]; simp [mul_comm],?_⟩
  intro β hβ
  obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hβ
  constructor
  · intro a ha
    have mem : q p * algebraMap (𝓞 K) K a ∈ (J p.1 : FractionalIdeal (𝓞 K)⁰ K) := by
      rw [←scale p]
      exact mem_singleton_mul.mpr ⟨_,mem_coeIdeal_of_mem _ ha,rfl⟩
    obtain ⟨b,_,hb⟩ := (mem_coeIdeal _).mp mem
    exact ⟨b,hb⟩
  · have nn : Algebra.norm F (t s) ≠ 0 := Algebra.norm_ne_zero_iff.mpr (nz s)
    have signnorm (b : Bool) : Algebra.norm F (if b then -1 else 1 : K)=1 := by
      cases b
      · simp
      · change Algebra.norm F (-1:K)=1
        rw [show (-1:K)=algebraMap F K (-1) by simp, Algebra.norm_algebraMap,
          Algebra.IsQuadraticExtension.finrank_eq_two F K]; norm_num
    dsimp only [q]; rw [map_mul,signnorm,one_mul,div_eq_mul_inv,map_mul,Algebra.norm_inv,norm p.1,mul_inv_cancel₀ nn]


end SawinNormFibers
open SawinNormFibers
open scoped Classical nonZeroDivisors NumberField
open NumberField FractionalIdeal


theorem absolute_fibers (F K : Type) [Field F] [NumberField F] [Field K] [NumberField K]
    [Algebra F K] [Algebra.IsQuadraticExtension F K]
    (L : Finset (Ideal (𝓞 K))) (nonempty : L.Nonempty) (nz : ∀ I ∈ L, I ≠ ⊥)
    (hn : ∀ I ∈ L, ∀ J ∈ L, Ideal.relNorm (𝓞 F) I = Ideal.relNorm (𝓞 F) J) :
    ∃ J₀ ∈ L, ∃ B : Finset K,
      (∀ β ∈ B, (∀ a ∈ J₀, ∃ b : 𝓞 K,
        algebraMap (𝓞 K) K b = β * algebraMap (𝓞 K) K a) ∧ Algebra.norm F β = 1) ∧
      L.card ≤ B.card * 2 ^ Module.finrank ℚ F * classNumber K := by
  classical
  let A := {j // j ∈ L}
  let : Nonempty A := nonempty.to_subtype
  let ideal (j : A) : (Ideal (𝓞 K))⁰ := ⟨j.val,mem_nonZeroDivisors_iff_ne_zero.mpr (nz _ j.property)⟩
  let c (j : A) := ClassGroup.mk0 (ideal j)
  obtain ⟨j₀,hclass⟩ := sawin_heavy c
  let E := {j : A // c j = c j₀}
  let e₀ : E := ⟨j₀,rfl⟩
  let : Nonempty E := ⟨e₀⟩
  have cls (i : E) : c j₀ = c i.val := i.property.symm
  obtain ⟨S,size,cover⟩ := sawin_unit_squares F
  have witness (i : E) : ∃ a : S, ∃ t : K, t ≠ 0 ∧
      spanSingleton (𝓞 K)⁰ t * (ideal j₀).val = ((ideal i.val).val : FractionalIdeal (𝓞 K)⁰ K) ∧
      Algebra.norm F t = algebraMap (𝓞 F) F (a.val : 𝓞 F) := by
    obtain ⟨b,hb,move,u,nu⟩ := sawin_principal F K (ideal j₀) (ideal i.val) (cls i) (hn _ j₀.property _ i.val.property)
    obtain ⟨a,ha,y,hu⟩ := cover u
    rw [hu] at nu
    exact ⟨⟨a,ha⟩,sawin_factor_units F K b hb move a y nu⟩
  choose label t ht mt nt using witness
  obtain ⟨e,hsquare⟩ := sawin_heavy label
  let D := {j : E // label j = label e}
  let root : D := ⟨e,rfl⟩
  let J (j : D) : Ideal (𝓞 K) := j.val.val.val
  have ji : Function.Injective J := fun i j h => Subtype.ext (Subtype.ext (Subtype.ext h))
  obtain ⟨B,count,good⟩ := sawin_signs F K root (ideal j₀).val J ji (fun j => t j.val)
    (fun j => ht j.val) (fun j => mt j.val) (fun j => by rw [nt,nt,j.property])
  refine ⟨J root,root.val.val.property,B,good,?_⟩
  have mass : L.card ≤ classNumber K * (S.card * Fintype.card D) := by
    have first : L.card ≤ classNumber K * Fintype.card E := by
      have ca : Nat.card A = L.card := by simp [Nat.card_eq_fintype_card,A]
      simpa only [classNumber,←Nat.card_eq_fintype_card,ca,E] using hclass
    have second : Fintype.card E ≤ S.card * Fintype.card D := by
      have cb : Nat.card S = S.card := by simp [Nat.card_eq_fintype_card]
      simpa only [←Nat.card_eq_fintype_card,cb,D] using hsquare
    exact first.trans (Nat.mul_le_mul_left _ second)
  calc
    _ ≤ classNumber K * (S.card * Fintype.card D) := mass
    _ = Fintype.card D * S.card * classNumber K := by ring
    _ ≤ B.card * 2 ^ Module.finrank ℚ F * classNumber K := by
      have h : Fintype.card D ≤ B.card := by omega
      gcongr
end Fibers

namespace SawinWide
open NumberField EuclideanGeometry Real Module Filter
open scoped EuclideanGeometry NumberField


theorem gain_per_degree (d : ℕ) (s : ℝ) (large : (5:ℝ)^(188*d) ≤ s * 89202980794122492566142873090593446023921664^d) :
    (1897137590064188545819787018382342682267975428761855001222473056385648716020711424:ℝ)^d ≤ (1 - 1/72 : ℝ)^(2*d) * s := by
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < 89202980794122492566142873090593446023921664^d)
  rw [mul_assoc, ← mul_pow]
  calc
    _ ≤ ((1 - 1/72 : ℝ)^2 * 5^188)^d :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) _
    _ = (1 - 1/72 : ℝ)^(2*d) * 5^(188*d) := by rw [mul_pow, pow_mul, pow_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left large (by positivity)

theorem gain_absorbs_two {d : ℕ} (hd : 1 ≤ d) :
    2 * (10889035741470030830827987437816582766592 : ℝ)^(2*d) ≤ 1897137590064188545819787018382342682267975428761855001222473056385648716020711424^d := by
  rw [pow_mul, ← le_div_iff₀ (by positivity), ← div_pow]
  exact le_trans (by norm_num : (2 : ℝ) ≤ (1897137590064188545819787018382342682267975428761855001222473056385648716020711424 / 10889035741470030830827987437816582766592^2)^1)
    (pow_le_pow_right₀ (by norm_num) hd)

theorem finite_bound {cost : ℝ} (cost_pos : 0 < cost) (cost_lt : cost ^ ((1:ℝ)/70) < (2:ℝ)^133) {d : ℕ} (hd : 1 ≤ d) (U : Finset ℝ²) (pos : 0 < U.card)
    (size : (U.card : ℝ) ≤ cost ^ (2*d))
    (density : (1897137590064188545819787018382342682267975428761855001222473056385648716020711424:ℝ)^d * U.card ≤ 2 * (unitDistNum U : ℝ)) :
    (1897137590064188545819787018382342682267975428761855001222473056385648716020711424:ℝ)^d ≤ U.card ∧
    (U.card : ℝ) ^ (1 + 1/70 : ℝ) ≤ (Erdos90.maxUnitDistances U.card : ℝ) := by
  have hpos : 0 < (U.card : ℝ) := by exact_mod_cast pos
  constructor
  · apply le_of_mul_le_mul_right _ hpos
    refine density.trans ?_
    have hb := unitDistNum_le_choose_two U
    rw [Nat.choose_two_right] at hb
    have h : 2 * unitDistNum U ≤ U.card * U.card :=
      (Nat.mul_le_mul_left 2 hb).trans ((Nat.mul_div_le _ 2).trans
        (Nat.mul_le_mul_left _ (Nat.sub_le _ _)))
    exact_mod_cast h
  · have hpow : (U.card : ℝ) ^ ((1:ℝ)/70) ≤ (10889035741470030830827987437816582766592:ℝ)^(2*d) := by
      calc
        _ ≤ (cost ^ (2*d)) ^ ((1:ℝ)/70) :=
          Real.rpow_le_rpow hpos.le size (by norm_num)
        _ = (cost ^ ((1:ℝ)/70)) ^ (2*d) := by
          rw [← Real.rpow_natCast_mul cost_pos.le, mul_comm, Real.rpow_mul_natCast cost_pos.le]
        _ ≤ _ := pow_le_pow_left₀ (Real.rpow_nonneg cost_pos.le _) (by
          simpa only [show (2:ℝ)^133 = 10889035741470030830827987437816582766592 by norm_num] using cost_lt.le) _
    have hm : (unitDistNum U : ℝ) ≤ (Erdos90.maxUnitDistances U.card : ℝ) :=
      Nat.cast_le.mpr (le_csSup (Erdos90.unitDistanceCounts_BddAbove _) ⟨U,rfl,rfl⟩)
    refine le_trans ?_ hm
    rw [Real.rpow_add hpos, Real.rpow_one]
    have h := mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left hpow (by norm_num : (0:ℝ) ≤ 2)).trans
        (gain_absorbs_two hd)) hpos.le
    linarith [h.trans density]

theorem field_bound (selected : List ℕ) (nodup : selected.Nodup) (len : selected.length = 376)
    (prime : ∀ p ∈ selected, p.Prime ∧ p % 4 = 1)
    (small : 144 * selected.prod ^ 2 + 1 < (2^133)^70) (F K : Type) [Field F] [NumberField F] [IsTotallyReal F]
    [Field K] [NumberField K] [IsTotallyComplex K] [Algebra F K]
    [Algebra.IsQuadraticExtension F K]
    (hd : 1 ≤ finrank ℚ F)
    (split : ∀ p ∈ selected, ∀ P ∈ (Ideal.span {(p:ℤ)}).primesOver (𝓞 F),
      P.ramificationIdx ℤ = 1 ∧ P.inertiaDeg ℤ ≤ 2 ∧ Nat.card (P.primesOver (𝓞 K)) = 2)
    (classes : (classNumber K : ℝ) ≤ 44601490397061246283071436545296723011960832 ^ finrank ℚ F) :
    ∃ U : Finset ℝ², (1897137590064188545819787018382342682267975428761855001222473056385648716020711424:ℝ)^finrank ℚ F ≤ U.card ∧
      (U.card : ℝ) ^ (1 + 1/70 : ℝ) ≤ (Erdos90.maxUnitDistances U.card : ℝ) := by
  let S := selected.toFinset
  have card_S : S.card = 376 := (List.toFinset_card_of_nodup nodup).trans len
  let cost : ℝ := 144 * (∏ p ∈ S, (p : ℝ)^2) + 1
  have cost_pos : 0 < cost := by unfold cost; positivity
  have cost_lt : cost ^ ((1:ℝ)/70) < (2:ℝ)^133 := by
    apply lt_of_pow_lt_pow_left₀ 70 (by positivity)
    rw [← Real.rpow_mul_natCast cost_pos.le, show (1:ℝ)/70 * (70:ℕ) = 1 by norm_num,
      Real.rpow_one]
    unfold cost
    rw [Finset.prod_pow, ← Nat.cast_prod, List.prod_toFinset _ nodup]
    rw [show selected.map (fun i => i) = selected by simp]
    exact_mod_cast small
  let d := finrank ℚ F
  have hd1 : 1 ≤ d := by unfold d; omega
  have primes : ∀ p ∈ S, p.Prime ∧ 1 ≤ (1:ℕ) ∧ 1 ≤ (2:ℕ) ∧ 1 ≤ (4:ℕ) :=
    fun p hp => ⟨(prime p (List.mem_toFinset.mp hp)).1,le_rfl,by decide,by decide⟩
  have ideals := H4Proof.h4_aux F K hd1 S (fun _ => 1) (fun _ => 2) (fun _ => 4)
    (89202980794122492566142873090593446023921664^d) (by positivity) primes (fun p hp => split p (List.mem_toFinset.mp hp))
  have packed := ideals (by
    intro L inh nz same
    obtain ⟨J,hJ,B,ok,bound⟩ := absolute_fibers F K L inh nz same
    refine ⟨J,hJ,B,ok,?_⟩
    have rb : (L.card : ℝ) ≤ (B.card : ℝ) * 2^d * classNumber K := by exact_mod_cast bound
    refine rb.trans ((mul_le_mul_of_nonneg_left classes (by positivity)).trans ?_)
    change _ * (44601490397061246283071436545296723011960832 : ℝ)^d ≤ _
    rw [show (89202980794122492566142873090593446023921664:ℝ) = 2 * 44601490397061246283071436545296723011960832 by norm_num, mul_pow]
    exact le_of_eq (by ring))
  obtain ⟨Λ,ρ,π₀,V,hρ,hΛ,inj,hV,hπ,costV,many⟩ := packed
  obtain ⟨U,pos,size,dens⟩ := O1SawinH1.lattice d hd1 72 (by norm_num) Λ ρ hρ hΛ π₀ inj V hV hπ
  have hcost : ρ⁻¹ ≤ ∏ p ∈ S, (p:ℝ)^2 := by
    refine costV.trans (le_of_eq (Finset.prod_congr rfl ?_))
    intro p _
    rw [show ((4:ℕ):ℝ) / (2 * ((1:ℕ):ℝ)) = ((2:ℕ):ℝ) by norm_num, Real.rpow_natCast]
  have hm : (5:ℝ)^(188*d) ≤ (V.card : ℝ) * 89202980794122492566142873090593446023921664^d := by
    refine le_trans (le_of_eq ?_) many
    rw [Finset.prod_const, card_S, ← Real.rpow_mul_natCast (by positivity)]
    rw [← Real.rpow_natCast (5:ℝ) (188*d)]
    congr 1
    · norm_num
    · unfold d
      push_cast
      ring
  refine ⟨U, finite_bound cost_pos cost_lt hd U pos (size.trans ?_) ?_⟩
  · apply pow_le_pow_left₀ (by positivity)
    unfold cost
    rw [div_eq_mul_inv, show (2:ℝ)*72 = 144 by norm_num]
    gcongr
  · exact (mul_le_mul_of_nonneg_right (gain_per_degree d _ hm)
      (Nat.cast_nonneg U.card)).trans dens

end SawinWide

open NumberField Module Real

theorem OMA.solution : OMA.R_Erdos90_erdos_90_variants_sawin_explicit_R4.H3 := by
  intro S nodup len prime small F _ _ _ root rad loc
  obtain ⟨K,fK,cK,nK,tK,alg,quad,disc,primes⟩ := WideSplitting.cm_for_real_field S prime F rad
    (fun p hp P hP => (loc p hp P hP).2)
  have rank : finrank ℚ K = 2 * finrank ℚ F := by
    rw [← Module.finrank_mul_finrank ℚ F K, Algebra.IsQuadraticExtension.finrank_eq_two F K, mul_comm]
  have pos : (discr F : ℝ) ≠ 0 := by exact_mod_cast discr_ne_zero F
  have bound : √|(discr K : ℝ)| ≤ ((2:ℝ)^127)^finrank ℚ F := by
    rw [(div_eq_iff (abs_ne_zero.mpr pos)).mp disc, ← sq, Real.sqrt_sq (abs_nonneg _)]
    exact root
  have h := SawinClass.class_bound K _ rank bound
  rw [show (2:ℝ)^145 = 44601490397061246283071436545296723011960832 by norm_num] at h
  rw [show (2:ℝ)^270 = 1897137590064188545819787018382342682267975428761855001222473056385648716020711424 by
    rw [show (270:ℕ) = 135 + 135 by rfl, pow_add]; norm_num]
  exact SawinWide.field_bound S nodup len prime small F K Module.finrank_pos
    (fun p hp P hP => ⟨(loc p hp P hP).1,(loc p hp P hP).2,primes p hp P hP⟩) h
