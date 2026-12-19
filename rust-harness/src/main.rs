#![forbid(unsafe_code)]

use l4virtio_ring_harness::run_adversarial_campaign;

fn main() {
    let seed = 0x4C34_5649_5254_494F;
    let report = run_adversarial_campaign(seed);
    println!("L4Virtio adversarial differential campaign (seed=0x{seed:016X})");
    println!(
        "  ring_wraparound_trials:      {}",
        report.ring_wraparound_trials
    );
    println!(
        "  descriptor_chain_trials:     {}",
        report.descriptor_chain_trials
    );
    println!(
        "  dma_overflow_trials:         {}",
        report.dma_overflow_trials
    );
    println!(
        "  toctou_mutation_trials:      {}",
        report.toctou_mutation_trials
    );
    println!(
        "  cross_port_isolation_trials: {}",
        report.cross_port_isolation_trials
    );
    println!("  total_trials:                {}", report.total_trials());
    println!(
        "  chain_outcomes:              accepted={}, rejected={}",
        report.chains_accepted, report.chains_rejected
    );
    println!(
        "  dma_outcomes:                accepted={}, rejected={}",
        report.dma_accepted, report.dma_rejected
    );
}
