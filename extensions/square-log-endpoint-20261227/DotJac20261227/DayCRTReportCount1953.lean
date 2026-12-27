import DotJac20261227.DayActualCRTGroup1953
import DotJac20261227.DaySchemeSelection1953

namespace DotJac20261227.DayCRTReportCount1953
open Finset
open scoped BigOperators Classical
open DotJac20261227.DaySchemeSelection1953 DotJac20261227.DayActualCRTGroup1953
noncomputable section

theorem degree_count (P Q : Finset ℕ) (report : ℕ→ℕ→Prop) :
    (∑q∈Q,degree P report q)=
      ((P ×ˢ Q).filter (fun z=>report z.1 z.2)).card := by
  calc
    _ = ∑q∈Q,∑p∈P,if report p q then (1:ℕ) else 0 := by
      apply sum_congr rfl
      intro q _
      unfold degree
      rw [←sum_filter]
      simp
    _ = ∑p∈P,∑q∈Q,if report p q then (1:ℕ) else 0 := sum_comm
    _ = ∑z∈P ×ˢ Q,if report z.1 z.2 then (1:ℕ) else 0 := by rw [sum_product]
    _ = _ := by rw [←sum_filter]; simp

theorem actual_bad_report_count (P Q : Finset ℕ) (B : Finset (ℕ×ℕ))
    (hB : B⊆P ×ˢ Q) (report : (ℕ×ℕ)→Prop) :
    (∑q∈Q,(degree P (fun p q=>(p,q)∈B ∧ report (p,q)) q:ℝ)) =
      ((B.filter report).card:ℝ) := by
  have he : ((P ×ˢ Q).filter (fun z=>z∈B ∧ report z))=B.filter report := by
    ext z
    simp only [mem_filter]
    exact ⟨fun h=>h.2,fun h=>⟨hB h.1,h⟩⟩
  have h := degree_count P Q (fun p q=>(p,q)∈B ∧ report (p,q))
  have h' : (∑q∈Q,degree P (fun p q=>(p,q)∈B ∧ report (p,q)) q)=((P ×ˢ Q).filter (fun z=>z∈B ∧ report z)).card := by simpa only [Prod.eta] using h
  rw [he] at h'
  exact_mod_cast h'

/-- A common qualified scheme supplies the precise true report-degree
mean used by the CRT group selection; no independence assumption. -/
theorem common_qualified_degree {Ω : Type*} [DecidableEq Ω]
    (w : ℝ) (hw:0<w) (P Q : Finset ℕ) (B : Finset (ℕ×ℕ)) (hB : B⊆P ×ˢ Q)
    (hBpos : 0<B.card)
    (hcard : (P.card:ℝ)*(Q.card:ℝ)/(2*w^6)≤(B.card:ℝ))
    (S : Finset Ω) (μ:Ω→ℝ) (qual:Ω→Prop) (report:(ℕ×ℕ)→Ω→Prop)
    (hμ:∀ω∈S,0≤μ ω) (hm:∑ω∈S,μ ω=1)
    (hdet:∀z∈B,1/w^60≤∑ω∈S.filter (fun ω=>qual ω∧report z ω),μ ω) :
    ∃ω∈S,qual ω ∧ (P.card:ℝ)*(Q.card:ℝ)/(4*w^66)≤
       ∑q∈Q,(degree P (fun p q=>(p,q)∈B ∧ report (p,q) ω) q:ℝ) := by
  obtain ⟨ω,hω,hqual,hdegree⟩:=common_qualified_scheme B S μ qual report hμ hm
    (p:=1/w^60) (by positivity) hBpos hdet
  refine ⟨ω,hω,hqual,?_⟩
  rw [actual_bad_report_count P Q B hB (fun z=>report z ω)]
  calc
    _ = (1/w^60)*((P.card:ℝ)*(Q.card:ℝ)/(2*w^6))/2 := by
      rw [show w^66=w^60*w^6 by ring]
      ring
    _ ≤ (1/w^60)*(B.card:ℝ)/2 := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hcard (by positivity)) (by norm_num)
    _ ≤ _ := hdegree
end
end DotJac20261227.DayCRTReportCount1953

